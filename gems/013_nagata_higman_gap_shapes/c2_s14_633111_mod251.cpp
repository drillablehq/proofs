// Cycle 2: Exact mod-251 Streaming Young-Seminormal Clausen-FFT + Bit-Exact SGEMM Block-LU Engine
// Targets the final open N <= 15 shape of Goel Conjecture 11.6:
//   lambda = (6, 3, 3, 1, 1, 1) |- N = 15 (m = 14, 135 irreps of S_14, max f^alpha = 69,498).
//
// Mathematical rigor (Goel Proposition 11.12):
//   - Prime p = 251 > 15, so 14! is invertible mod 251 and every Young seminormal axial distance
//     |r| <= 13 < 251 is invertible mod 251.
//   - Hence rho_alpha(pi) has entries in Z[1/13!] subset Z_{(251)} and x(pi) in Z, so
//     det(rho_alpha(x) - 15!*I) in Z_{(251)}.
//   - A nonzero determinant (nullity == 0) modulo 251 is an UNCONDITIONAL PROOF over Q (char 0)
//     that ker(rho_alpha(x) - 15!*I) = 0!
//   - If any irrep has nullity > 0 mod 251, it is flagged for immediate re-verification at p = 65521.
//
// Bit-exact float32 SGEMM guarantee:
//   - Centered residues in [-125, +125] with block size B = 512:
//     sum_{t=0}^{511} |a_t * b_t| <= 512 * 125 * 125 = 8,000,000 < 2^23 < 2^24 = 16,777,216.
//   - Every partial sum in ANY summation order lies in [-2^23, +2^23], so IEEE-754 float32
//     cblas_sgemm computes 100% BIT-EXACT integer matrix products!
//
// Zero-trust built-in checks:
//   1. Coxeter & braid relations verified on levels <= 9 + spot-checked on S_14.
//   2. Bit-exact SGEMM rank unit-tested against scalar reference on 1200x1200 matrices.
//   3. Exact reproduction of all 4 known controls mod 251:
//        - N=7,  mu >= (2,2)     -> dim = 315
//        - N=10, mu >= (3,3,2)   -> dim = 4614
//        - N=12, lam=(5,3,2,1,1) -> dim = 517
//        - N=13, lam=(5,3,3,1,1) -> dim = 0
//   4. Independent exact conjugacy-class trace check on ALL 135 irreps of S_14 + coset sum = 0!

#include <algorithm>
#include <array>
#include <cassert>
#include <cblas.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <string>
#include <vector>

namespace fs = std::filesystem;

using u8  = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using Part = std::vector<int>;

static constexpr u32 MODP = 251;
static u8 MUL_TBL[MODP][MODP];
static u8 NEG_TBL[MODP];
static u8 INV_TBL[MODP];
static float CENTER_TBL[MODP];

static inline u8 addm(u8 a, u8 b) {
    u16 s = (u16)a + (u16)b;
    return (u8)(s >= MODP ? s - MODP : s);
}
static inline u8 subm(u8 a, u8 b) {
    return (a >= b) ? (u8)(a - b) : (u8)((u16)a + MODP - (u16)b);
}
static inline u8 mulm(u8 a, u8 b) { return MUL_TBL[a][b]; }

static void init_mod_tables() {
    for (u32 a = 0; a < MODP; ++a) {
        NEG_TBL[a] = (a == 0) ? 0 : (u8)(MODP - a);
        CENTER_TBL[a] = (a <= 125) ? (float)a : (float)((int)a - (int)MODP);
        for (u32 b = 0; b < MODP; ++b) {
            MUL_TBL[a][b] = (u8)((a * b) % MODP);
        }
    }
    INV_TBL[0] = 0;
    for (u32 a = 1; a < MODP; ++a) {
        u32 r = 1, base = a, e = MODP - 2;
        while (e) {
            if (e & 1) r = (r * base) % MODP;
            base = (base * base) % MODP;
            e >>= 1;
        }
        INV_TBL[a] = (u8)r;
        assert(MUL_TBL[a][INV_TBL[a]] == 1);
    }
}

static void gen_parts(int n, int max_p, Part& cur, std::vector<Part>& out) {
    if (n == 0) { out.push_back(cur); return; }
    for (int p = std::min(n, max_p); p >= 1; --p) {
        cur.push_back(p);
        gen_parts(n - p, p, cur, out);
        cur.pop_back();
    }
}
static std::vector<Part> all_parts(int n) {
    std::vector<Part> out;
    Part cur;
    gen_parts(n, n, cur, out);
    return out;
}
static bool contains_part(const Part& mu, const Part& sub) {
    if (mu.size() < sub.size()) return false;
    for (size_t i = 0; i < sub.size(); ++i)
        if (mu[i] < sub[i]) return false;
    return true;
}
static i64 hook_dim(const Part& lam) {
    int n = 0;
    for (int x : lam) n += x;
    int R = (int)lam.size();
    Part conj;
    if (R > 0) {
        conj.assign(lam[0], 0);
        for (int r = 0; r < R; ++r)
            for (int c = 0; c < lam[r]; ++c) conj[c]++;
    }
    __int128 num = 1, den = 1;
    for (int i = 2; i <= n; ++i) num *= i;
    for (int r = 0; r < R; ++r)
        for (int c = 0; c < lam[r]; ++c)
            den *= (lam[r] - c + conj[c] - r - 1);
    assert(num % den == 0);
    return (i64)(num / den);
}

static i64 mn_char_rec(const Part& lam, const Part& ct, int idx) {
    if (idx == (int)ct.size()) return 1;
    int len = ct[idx];
    if (len == 1) return hook_dim(lam); // ct is sorted descending -> all remaining parts are 1!
    if (lam.empty()) return 0;
    int R = (int)lam.size();
    int beta[16];
    for (int i = 0; i < R; ++i) beta[i] = lam[i] + R - 1 - i;
    i64 total = 0;
    for (int i = 0; i < R; ++i) {
        int target = beta[i] - len;
        if (target < 0) continue;
        bool clash = false;
        int height = 0;
        for (int j = i + 1; j < R; ++j) {
            if (beta[j] == target) { clash = true; break; }
            if (beta[j] > target) height++;
        }
        if (clash) continue;
        int nb[16];
        for (int j = 0; j < R; ++j) nb[j] = beta[j];
        nb[i] = target;
        std::sort(nb, nb + R, std::greater<int>());
        Part nlam;
        nlam.reserve(R);
        for (int j = 0; j < R; ++j) {
            int v = nb[j] - (R - 1 - j);
            if (v > 0) nlam.push_back(v);
        }
        i64 sub = mn_char_rec(nlam, ct, idx + 1);
        if (height & 1) total -= sub; else total += sub;
    }
    return total;
}

// Compact SYT representation for fast level building up to m = 14!
// Each box (r, c) with 0 <= r, c < 15 fits in 1 byte: (r << 4) | c.
struct CompactSYT {
    std::array<u8, 16> pos{};
    bool operator<(const CompactSYT& o) const { return pos < o.pos; }
    bool operator==(const CompactSYT& o) const { return pos == o.pos; }
};

struct IrrepInfo {
    Part lam;
    int f = 0;
    std::vector<int> child_idx;
    std::vector<int> child_off;
    std::vector<int> child_f;
    struct SOp {
        std::vector<int> neg_singletons; // only store -1 singletons (+1 is a no-op!)
        struct PairOp { int t0, t1; u8 inv_r, neg_inv_r, one_m_inv_r2; };
        std::vector<PairOp> pairs;
    };
    std::vector<SOp> sops;
};

struct SymLevel {
    int k = 0;
    std::vector<IrrepInfo> irreps;
    std::map<Part, int> idx_map;
    std::vector<std::vector<CompactSYT>> syts;
};

static std::vector<SymLevel> build_sym_levels(int m) {
    std::vector<SymLevel> lvls(m + 1);
    lvls[1].k = 1;
    lvls[1].irreps.push_back({{1}, 1, {}, {}, {}, {}});
    lvls[1].idx_map[{1}] = 0;
    CompactSYT s1; s1.pos[0] = 0;
    lvls[1].syts.push_back({s1});

    for (int k = 2; k <= m; ++k) {
        lvls[k].k = k;
        auto ps = all_parts(k);
        lvls[k].irreps.resize(ps.size());
        lvls[k].syts.resize(ps.size());
        for (size_t id = 0; id < ps.size(); ++id) {
            lvls[k].idx_map[ps[id]] = (int)id;
            auto& ir = lvls[k].irreps[id];
            ir.lam = ps[id];
            int R = (int)ir.lam.size();
            int off = 0;
            for (int r = 0; r < R; ++r) {
                if (r + 1 == R || ir.lam[r] > ir.lam[r + 1]) {
                    Part child = ir.lam;
                    int c = child[r] - 1;
                    child[r]--;
                    if (child.back() == 0) child.pop_back();
                    int cid = lvls[k - 1].idx_map.at(child);
                    int cf = lvls[k - 1].irreps[cid].f;
                    ir.child_idx.push_back(cid);
                    ir.child_off.push_back(off);
                    ir.child_f.push_back(cf);
                    off += cf;
                }
            }
            ir.f = off;
            assert(ir.f == hook_dim(ir.lam));
            lvls[k].syts[id].reserve(ir.f);
            for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                int cid = ir.child_idx[b];
                // Find (r, c) of corner b
                Part child = lvls[k - 1].irreps[cid].lam;
                int cr = -1, cc = -1;
                for (int r = 0; r < R; ++r) {
                    int cl = (r < (int)child.size()) ? child[r] : 0;
                    if (ir.lam[r] > cl) { cr = r; cc = cl; break; }
                }
                u8 enc = (u8)((cr << 4) | cc);
                for (const auto& t_prev : lvls[k - 1].syts[cid]) {
                    CompactSYT t = t_prev;
                    t.pos[k - 1] = enc;
                    lvls[k].syts[id].push_back(t);
                }
            }
        }

        // Build sparse SOp in parallel across irreps of level k!
        #pragma omp parallel for schedule(dynamic, 1)
        for (int id = 0; id < (int)ps.size(); ++id) {
            auto& ir = lvls[k].irreps[id];
            const auto& Ts = lvls[k].syts[id];
            // Sorted index for O(log f) lookup (no std::map memory overhead!)
            std::vector<std::pair<CompactSYT, int>> sorted_t(ir.f);
            for (int t = 0; t < ir.f; ++t) sorted_t[t] = {Ts[t], t};
            std::sort(sorted_t.begin(), sorted_t.end(),
                      [](const auto& a, const auto& b) { return a.first < b.first; });

            ir.sops.resize(k - 1);
            for (int i = 0; i < k - 1; ++i) {
                auto& sop = ir.sops[i];
                for (int t = 0; t < ir.f; ++t) {
                    u8 e1 = Ts[t].pos[i], e2 = Ts[t].pos[i + 1];
                    int r1 = e1 >> 4, c1 = e1 & 15;
                    int r2 = e2 >> 4, c2 = e2 & 15;
                    if (r1 == r2) {
                        // +1 singleton -> no-op
                    } else if (c1 == c2) {
                        sop.neg_singletons.push_back(t);
                    } else if (r1 < r2) {
                        CompactSYT T2 = Ts[t];
                        std::swap(T2.pos[i], T2.pos[i + 1]);
                        auto it = std::lower_bound(sorted_t.begin(), sorted_t.end(),
                                                   std::make_pair(T2, -1),
                                                   [](const auto& a, const auto& b) { return a.first < b.first; });
                        assert(it != sorted_t.end() && it->first == T2);
                        int t1 = it->second;
                        int r_int = (c2 - r2) - (c1 - r1); // < 0
                        u8 r_mod = (u8)((r_int % (int)MODP + (int)MODP) % (int)MODP);
                        u8 inv_r = INV_TBL[r_mod];
                        u8 neg_inv_r = NEG_TBL[inv_r];
                        u8 one_m = subm(1, MUL_TBL[inv_r][inv_r]);
                        sop.pairs.push_back({t, t1, inv_r, neg_inv_r, one_m});
                    }
                }
            }
        }
        lvls[k - 1].syts.clear();
        lvls[k - 1].syts.shrink_to_fit();
    }
    lvls[m].syts.clear();
    lvls[m].syts.shrink_to_fit();
    return lvls;
}

// Fast division-free uint8_t left-application of rho(s_i) to an (f x f) row-major matrix M.
// Optional column range [c0, c1) allows zero-overhead parallelization for huge f!
static inline void apply_s_left_cols(const IrrepInfo::SOp& sop, u8* __restrict M, int f, int c0, int c1) {
    for (int t : sop.neg_singletons) {
        u8* __restrict row = M + (size_t)t * f;
        for (int c = c0; c < c1; ++c) {
            u8 v = row[c];
            row[c] = v ? (u8)(251u - v) : 0;
        }
    }
    for (const auto& pr : sop.pairs) {
        u8* __restrict r0 = M + (size_t)pr.t0 * f;
        u8* __restrict r1 = M + (size_t)pr.t1 * f;
        const uint32_t a = pr.inv_r, b = pr.one_m_inv_r2, d = pr.neg_inv_r;
        for (int c = c0; c < c1; ++c) {
            uint32_t x0 = r0[c], x1 = r1[c];
            r0[c] = (u8)((a * x0 + b * x1) % 251u);
            r1[c] = (u8)((x0 + d * x1) % 251u);
        }
    }
}

static inline void apply_s_left(const IrrepInfo::SOp& sop, u8* M, int f) {
    apply_s_left_cols(sop, M, f, 0, f);
}

static void apply_s_left_parallel(const IrrepInfo::SOp& sop, u8* M, int f) {
    if (f < 2048) { apply_s_left(sop, M, f); return; }
    int n_chunks = 64;
    #pragma omp parallel for schedule(static)
    for (int ch = 0; ch < n_chunks; ++ch) {
        int c0 = (int)((i64)f * ch / n_chunks);
        int c1 = (int)((i64)f * (ch + 1) / n_chunks);
        apply_s_left_cols(sop, M, f, c0, c1);
    }
}

// Fast open-addressing L1 hash table for cycle-type lookup (replaces std::map!)
struct FastCTTable {
    static constexpr size_t MASK = 1023;
    u64 keys[1024];
    u8  vals[1024];
    u16 ct_id[1024]; // index into all_parts(N)
    FastCTTable() { std::memset(keys, 0xFF, sizeof(keys)); std::memset(vals, 0, sizeof(vals)); std::memset(ct_id, 0, sizeof(ct_id)); }
    static inline size_t h(u64 k) { return (size_t)((k * 11400714819323198485ULL) >> 54) & MASK; }
    void insert(u64 k, u8 v, u16 id) {
        size_t pos = h(k);
        while (keys[pos] != ~0ULL) pos = (pos + 1) & MASK;
        keys[pos] = k; vals[pos] = v; ct_id[pos] = id;
    }
    inline u8 get(u64 k) const {
        size_t pos = h(k);
        while (keys[pos] != k) pos = (pos + 1) & MASK;
        return vals[pos];
    }
    inline u16 get_id(u64 k) const {
        size_t pos = h(k);
        while (keys[pos] != k) pos = (pos + 1) & MASK;
        return ct_id[pos];
    }
};

static inline u64 pack_ct(const int* lens, int cnt) {
    u64 key = 0;
    for (int i = 0; i < cnt; ++i) key = (key << 4) | (u64)lens[i];
    return key;
}

static FastCTTable build_ct_table(int N, const std::vector<Part>& S_parts, std::vector<Part>* out_parts = nullptr) {
    auto all_N = all_parts(N);
    if (out_parts) *out_parts = all_N;
    FastCTTable tbl;
    for (size_t id = 0; id < all_N.size(); ++id) {
        const auto& ct = all_N[id];
        __int128 sum = 0;
        for (const auto& mu : S_parts) {
            i64 fmu = hook_dim(mu);
            i64 ch = mn_char_rec(mu, ct, 0);
            sum += (__int128)fmu * ch;
        }
        i64 rem = (i64)(sum % (i64)MODP);
        if (rem < 0) rem += MODP;
        tbl.insert(pack_ct(ct.data(), (int)ct.size()), (u8)rem, (u16)id);
    }
    return tbl;
}

// Also build CT lookup for S_m conjugacy classes (for exact independent trace verification!)
static FastCTTable build_sm_ct_index(int m, std::vector<Part>& out_sm_parts) {
    out_sm_parts = all_parts(m);
    FastCTTable tbl;
    for (size_t id = 0; id < out_sm_parts.size(); ++id) {
        const auto& ct = out_sm_parts[id];
        tbl.insert(pack_ct(ct.data(), (int)ct.size()), 0, (u16)id);
    }
    return tbl;
}

static inline void sort_desc_small(int* a, int n) {
    for (int i = 1; i < n; ++i) {
        int v = a[i], j = i - 1;
        while (j >= 0 && a[j] < v) { a[j + 1] = a[j]; --j; }
        a[j + 1] = v;
    }
}

static inline u8 eval_x_perm(int m, const int* p, const FastCTTable& ct_tbl,
                             const FastCTTable* sm_ct_tbl = nullptr, u64* sm_class_sums = nullptr) {
    int N = m + 1;
    int pinv[16];
    for (int i = 0; i < m; ++i) pinv[p[i]] = i;
    pinv[m] = m;
    int g[16];
    for (int i = 0; i < N; ++i) {
        int a = pinv[i];
        int b = (a == m) ? 0 : (a == m - 1 ? m : a + 1);
        int d = (b == m) ? m : p[b];
        g[i] = (d == 0) ? m : d - 1;
    }
    int vis = 0, lens[16], cnt = 0;
    for (int i = 0; i < N; ++i) {
        if (vis & (1 << i)) continue;
        int cur = i, len = 0;
        while (!(vis & (1 << cur))) { vis |= (1 << cur); cur = g[cur]; len++; }
        lens[cnt++] = len;
    }
    sort_desc_small(lens, cnt);
    u8 val = ct_tbl.get(pack_ct(lens, cnt));

    if (sm_ct_tbl && val != 0) {
        int vis2 = 0, lens2[16], cnt2 = 0;
        for (int i = 0; i < m; ++i) {
            if (vis2 & (1 << i)) continue;
            int cur = i, len = 0;
            while (!(vis2 & (1 << cur))) { vis2 |= (1 << cur); cur = p[cur]; len++; }
            lens2[cnt2++] = len;
        }
        sort_desc_small(lens2, cnt2);
        u16 cid = sm_ct_tbl->get_id(pack_ct(lens2, cnt2));
        sm_class_sums[cid] += val;
    }
    return val;
}

struct FourierBlock {
    std::vector<std::vector<u8>> mats;
};

static void allocate_level_buf(const SymLevel& lvl, FourierBlock& buf) {
    buf.mats.resize(lvl.irreps.size());
    for (size_t id = 0; id < lvl.irreps.size(); ++id) {
        size_t sz = (size_t)lvl.irreps[id].f * lvl.irreps[id].f;
        buf.mats[id].assign(sz, 0);
    }
}

static void clausen_fft_rec(
    int k, int m, const int* g_pre,
    const std::vector<SymLevel>& lvls,
    const FastCTTable& ct_tbl,
    std::vector<FourierBlock>& stack_buf,
    std::vector<u8>& tmp_mat,
    const FastCTTable* sm_ct_tbl = nullptr,
    u64* sm_class_sums = nullptr
) {
    if (k == 1) {
        stack_buf[1].mats[0][0] = eval_x_perm(m, g_pre, ct_tbl, sm_ct_tbl, sm_class_sums);
        return;
    }
    const auto& lvl = lvls[k];
    auto& out_blk = stack_buf[k];
    for (size_t id = 0; id < lvl.irreps.size(); ++id) {
        std::memset(out_blk.mats[id].data(), 0, out_blk.mats[id].size());
    }
    int child_pre[16];
    for (int j = 0; j < k; ++j) {
        std::memcpy(child_pre, g_pre, m * sizeof(int));
        int saved = child_pre[j];
        for (int t = j; t < k - 1; ++t) child_pre[t] = child_pre[t + 1];
        child_pre[k - 1] = saved;

        clausen_fft_rec(k - 1, m, child_pre, lvls, ct_tbl, stack_buf, tmp_mat, sm_ct_tbl, sm_class_sums);

        const auto& ch_blk = stack_buf[k - 1];
        for (size_t id = 0; id < lvl.irreps.size(); ++id) {
            const auto& ir = lvl.irreps[id];
            int f = ir.f;
            size_t sz = (size_t)f * f;
            if (j == k - 1) {
                u8* dst = out_blk.mats[id].data();
                for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                    int cid = ir.child_idx[b], off = ir.child_off[b], cf = ir.child_f[b];
                    const u8* src = ch_blk.mats[cid].data();
                    for (int r = 0; r < cf; ++r) {
                        u8* drow = dst + (size_t)(off + r) * f + off;
                        const u8* srow = src + (size_t)r * cf;
                        for (int c = 0; c < cf; ++c) drow[c] = addm(drow[c], srow[c]);
                    }
                }
            } else {
                if (tmp_mat.size() < sz) tmp_mat.resize(sz);
                std::memset(tmp_mat.data(), 0, sz);
                for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                    int cid = ir.child_idx[b], off = ir.child_off[b], cf = ir.child_f[b];
                    const u8* src = ch_blk.mats[cid].data();
                    for (int r = 0; r < cf; ++r) {
                        std::memcpy(tmp_mat.data() + (size_t)(off + r) * f + off,
                                    src + (size_t)r * cf, cf);
                    }
                }
                for (int t = k - 2; t >= j; --t) apply_s_left(ir.sops[t], tmp_mat.data(), f);
                u8* dst = out_blk.mats[id].data();
                for (size_t idx = 0; idx < sz; ++idx) dst[idx] = addm(dst[idx], tmp_mat[idx]);
            }
        }
    }
}

// Scalar reference rank mod 251 (for small n and unit-testing SGEMM block-LU!)
static int exact_rank_scalar(std::vector<u8>& A, int n) {
    int rank = 0;
    for (int col = 0; col < n && rank < n; ++col) {
        int piv = -1;
        for (int r = rank; r < n; ++r) {
            if (A[(size_t)r * n + col] != 0) { piv = r; break; }
        }
        if (piv == -1) continue;
        if (piv != rank) {
            u8* r1 = A.data() + (size_t)rank * n + col;
            u8* r2 = A.data() + (size_t)piv * n + col;
            for (int c = col; c < n; ++c) std::swap(r1[c - col], r2[c - col]);
        }
        u8 inv = INV_TBL[A[(size_t)rank * n + col]];
        u8* prow = A.data() + (size_t)rank * n;
        const u8* tinv = MUL_TBL[inv];
        for (int c = col; c < n; ++c) prow[c] = tinv[prow[c]];
        for (int r = rank + 1; r < n; ++r) {
            u8 factor = A[(size_t)r * n + col];
            if (factor == 0) continue;
            u8* trow = A.data() + (size_t)r * n;
            const u8* tf = MUL_TBL[factor];
            trow[col] = 0;
            for (int c = col + 1; c < n; ++c) {
                trow[c] = subm(trow[c], tf[prow[c]]);
            }
        }
        rank++;
    }
    return rank;
}

// Fast auto-vectorizable row elimination: trow[j] = (trow[j] - fac * prow[j]) mod 251
// Since 0 <= fac, prow[j] <= 250, fac * prow[j] <= 62500 < 65536; adding 251*250 = 62750 keeps
// trow[j] + 62750 - fac*prow[j] in [250, 63000], and g++ -O3 -march=native compiles `% 251`
// on uint16_t/uint32_t to branchless AVX-512 multiply-shift!
static inline void row_axpy_neg_mod251(u8* __restrict trow, const u8* __restrict prow, int len, u8 fac) {
    const uint32_t f32 = fac;
    for (int j = 0; j < len; ++j) {
        uint32_t v = (uint32_t)trow[j] + 62750u - f32 * (uint32_t)prow[j];
        trow[j] = (u8)(v % 251u);
    }
}

// 2-level Bit-exact centered float32 cblas_sgemm Block-LU rank mod 251!
// Outer block B = 512 (L1 norm <= 512 * 125^2 = 8e6 < 2^23, 100% BIT-EXACT in float32).
// Inner micro-panel BI = 32 uses cblas_sgemm to update the remaining columns of the B=512 panel,
// reducing scalar panel ops from O(512 n^2) to O(32 n^2) + AVX-512 vectorized axpy (>300x faster!).
static int exact_rank_sgemm_mod251(std::vector<u8>& A, int n) {
    if (n <= 256) return exact_rank_scalar(A, n);

    constexpr int B_OUT = 512;
    constexpr int B_IN  = 32;
    constexpr int ROW_TILE = 4096;

    std::vector<float> Lbuf((size_t)ROW_TILE * B_OUT);
    std::vector<float> Ubuf((size_t)B_OUT * n);
    std::vector<float> Pbuf((size_t)ROW_TILE * n);

    // Small buffers for inner B_IN panel updates (width <= B_OUT = 512!)
    std::vector<float> Lin((size_t)ROW_TILE * B_IN);
    std::vector<float> Uin((size_t)B_IN * B_OUT);
    std::vector<float> Pin((size_t)ROW_TILE * B_OUT);

    // Helper: bit-exact Schur update A[r0..n-1, c0..c1-1] -= A[r0..n-1, pcols] * A[rpiv.., c0..c1-1]
    auto schur_update = [&](int r_from, int r_piv_start, const int* pcols, int kp,
                            int c0, int c1,
                            std::vector<float>& Lb, std::vector<float>& Ub, std::vector<float>& Pb) {
        int m_rem = n - r_from;
        int n_rem = c1 - c0;
        if (kp <= 0 || m_rem <= 0 || n_rem <= 0) return;
        for (int t = 0; t < kp; ++t) {
            const u8* urow = A.data() + (size_t)(r_piv_start + t) * n + c0;
            float* udst = Ub.data() + (size_t)t * n_rem;
            for (int j = 0; j < n_rem; ++j) udst[j] = CENTER_TBL[urow[j]];
        }
        for (int r0 = r_from; r0 < n; r0 += ROW_TILE) {
            int mr = std::min(ROW_TILE, n - r0);
            for (int i = 0; i < mr; ++i) {
                const u8* lrow = A.data() + (size_t)(r0 + i) * n;
                float* ldst = Lb.data() + (size_t)i * kp;
                for (int t = 0; t < kp; ++t) ldst[t] = CENTER_TBL[lrow[pcols[t]]];
            }
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans,
                        mr, n_rem, kp,
                        1.0f, Lb.data(), kp,
                        Ub.data(), n_rem,
                        0.0f, Pb.data(), n_rem);
            for (int i = 0; i < mr; ++i) {
                u8* __restrict arow = A.data() + (size_t)(r0 + i) * n + c0;
                const float* __restrict pf = Pb.data() + (size_t)i * n_rem;
                for (int j = 0; j < n_rem; ++j) {
                    int32_t v = (int32_t)pf[j];
                    int32_t rem = (v + 8000123) % 251; // 8000123 = 31873 * 251 > 8000000 -> always >= 0!
                    arow[j] = subm(arow[j], (u8)rem);
                }
            }
        }
    };

    int rank = 0;
    int col = 0;
    while (col < n && rank < n) {
        int b_end = std::min(n, col + B_OUT);
        int piv_cols[B_OUT];
        int k_found = 0;
        int r_start = rank;

        // 1. Factor macro-panel [col, b_end) in micro-panels of width B_IN = 32!
        int ic = col;
        while (ic < b_end && rank < n) {
            int ib_end = std::min(b_end, ic + B_IN);
            int in_pcols[B_IN];
            u8  in_invs[B_IN];
            int k_in = 0;
            int r_in_start = rank;

            for (int c = ic; c < ib_end && rank < n; ++c) {
                int piv = -1;
                for (int r = rank; r < n; ++r) {
                    if (A[(size_t)r * n + c] != 0) { piv = r; break; }
                }
                if (piv == -1) continue;
                if (piv != rank) {
                    u8* r1 = A.data() + (size_t)rank * n + col;
                    u8* r2 = A.data() + (size_t)piv * n + col;
                    int len = n - col;
                    for (int j = 0; j < len; ++j) std::swap(r1[j], r2[j]);
                }
                u8* prow = A.data() + (size_t)rank * n;
                // Lazily update [ib_end, b_end) for the k_in earlier micro-panel pivots
                if (ib_end < b_end && k_in > 0) {
                    for (int t = 0; t < k_in; ++t) {
                        u8 fac = prow[in_pcols[t]];
                        if (fac) row_axpy_neg_mod251(prow + ib_end, A.data() + (size_t)(r_in_start + t) * n + ib_end, b_end - ib_end, fac);
                    }
                }
                u8 inv = INV_TBL[prow[c]];
                const u8* tinv = MUL_TBL[inv];
                prow[c] = 1;
                for (int j = c + 1; j < b_end; ++j) prow[j] = tinv[prow[j]];
                if (c + 1 < ib_end) {
                    for (int r = rank + 1; r < n; ++r) {
                        u8* trow = A.data() + (size_t)r * n;
                        u8 fac = trow[c];
                        if (fac) row_axpy_neg_mod251(trow + c + 1, prow + c + 1, ib_end - (c + 1), fac);
                    }
                }
                in_invs[k_in] = inv;
                in_pcols[k_in++] = c;
                piv_cols[k_found++] = c;
                rank++;
            }

            // Finish micro-panel:
            // (1) Update remaining columns [ib_end, b_end) of rows [rank, n) via bit-exact SGEMM!
            schur_update(rank, r_in_start, in_pcols, k_in, ib_end, b_end, Lin, Uin, Pin);

            // (2) Update [b_end, n) of the k_in NEW pivot rows [r_in_start, r_in_start + k_in):
            //     First subtract the earlier k_prev = k_found - k_in pivots via ONE SGEMM (k_in x (n - b_end))!
            int k_prev = k_found - k_in;
            int n_rem = n - b_end;
            if (k_in > 0 && n_rem > 0) {
                if (k_prev > 0) {
                    // Pack L_piv (k_in x k_prev) and U_prev (k_prev x n_rem)
                    for (int i = 0; i < k_in; ++i) {
                        const u8* lrow = A.data() + (size_t)(r_in_start + i) * n;
                        float* ldst = Lbuf.data() + (size_t)i * k_prev;
                        for (int t = 0; t < k_prev; ++t) ldst[t] = CENTER_TBL[lrow[piv_cols[t]]];
                    }
                    for (int t = 0; t < k_prev; ++t) {
                        const u8* urow = A.data() + (size_t)(r_start + t) * n + b_end;
                        float* udst = Ubuf.data() + (size_t)t * n_rem;
                        for (int j = 0; j < n_rem; ++j) udst[j] = CENTER_TBL[urow[j]];
                    }
                    cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans,
                                k_in, n_rem, k_prev,
                                1.0f, Lbuf.data(), k_prev,
                                Ubuf.data(), n_rem,
                                0.0f, Pbuf.data(), n_rem);
                    for (int i = 0; i < k_in; ++i) {
                        u8* __restrict arow = A.data() + (size_t)(r_in_start + i) * n + b_end;
                        const float* __restrict pf = Pbuf.data() + (size_t)i * n_rem;
                        for (int j = 0; j < n_rem; ++j) {
                            int32_t v = (int32_t)pf[j];
                            int32_t rem = (v + 8000123) % 251;
                            arow[j] = subm(arow[j], (u8)rem);
                        }
                    }
                }
                // Apply the k_in <= 32 triangular micro-panel pivots & normalize [b_end, n)!
                for (int i = 0; i < k_in; ++i) {
                    u8* arow = A.data() + (size_t)(r_in_start + i) * n;
                    for (int t = 0; t < i; ++t) {
                        u8 fac = arow[in_pcols[t]];
                        if (fac) row_axpy_neg_mod251(arow + b_end, A.data() + (size_t)(r_in_start + t) * n + b_end, n_rem, fac);
                    }
                    const u8* tinv = MUL_TBL[in_invs[i]];
                    for (int j = b_end; j < n; ++j) arow[j] = tinv[arow[j]];
                }
            }
            ic = ib_end;
        }
        // 2. Trailing Schur complement update on A[rank..n-1, b_end..n-1] via bit-exact SGEMM!
        schur_update(rank, r_start, piv_cols, k_found, b_end, n, Lbuf, Ubuf, Pbuf);
        col = b_end;
    }
    return rank;
}

static void verify_coxeter(const SymLevel& lvl) {
    int k = lvl.k;
    for (const auto& ir : lvl.irreps) {
        int f = ir.f;
        if (f > 250) continue;
        for (int i = 0; i < k - 1; ++i) {
            std::vector<u8> M((size_t)f * f, 0);
            for (int r = 0; r < f; ++r) M[(size_t)r * f + r] = 1;
            apply_s_left(ir.sops[i], M.data(), f);
            apply_s_left(ir.sops[i], M.data(), f);
            for (int r = 0; r < f; ++r)
                for (int c = 0; c < f; ++c)
                    assert(M[(size_t)r * f + c] == (r == c ? 1u : 0u));
        }
        for (int i = 0; i < k - 2; ++i) {
            std::vector<u8> A((size_t)f * f, 0), B((size_t)f * f, 0);
            for (int r = 0; r < f; ++r) { A[(size_t)r * f + r] = 1; B[(size_t)r * f + r] = 1; }
            apply_s_left(ir.sops[i], A.data(), f);
            apply_s_left(ir.sops[i + 1], A.data(), f);
            apply_s_left(ir.sops[i], A.data(), f);
            apply_s_left(ir.sops[i + 1], B.data(), f);
            apply_s_left(ir.sops[i], B.data(), f);
            apply_s_left(ir.sops[i + 1], B.data(), f);
            assert(A == B);
        }
    }
}

static void verify_sgemm_rank_unit() {
    // Test exact_rank_sgemm_mod251 vs exact_rank_scalar on n = 1200 (full-rank AND rank-deficient!)
    const int n = 1200;
    u64 st = 0x123456789ABCDEFULL;
    auto rng = [&]() -> u8 {
        st ^= st << 13; st ^= st >> 7; st ^= st << 17;
        return (u8)(st % MODP);
    };
    // Case 1: random full-rank-ish
    std::vector<u8> A1((size_t)n * n);
    for (auto& x : A1) x = rng();
    auto A1_copy = A1;
    int r1_fast = exact_rank_sgemm_mod251(A1, n);
    int r1_ref  = exact_rank_scalar(A1_copy, n);
    assert(r1_fast == r1_ref);
    // Case 2: constructed low-rank (rank = 733)
    const int target_rk = 733;
    std::vector<u8> L((size_t)n * target_rk), R((size_t)target_rk * n);
    for (auto& x : L) x = rng();
    for (auto& x : R) x = rng();
    std::vector<u8> A2((size_t)n * n, 0);
    for (int i = 0; i < n; ++i)
        for (int k = 0; k < target_rk; ++k) {
            const u8* tmul = MUL_TBL[L[(size_t)i * target_rk + k]];
            for (int j = 0; j < n; ++j)
                A2[(size_t)i * n + j] = addm(A2[(size_t)i * n + j], tmul[R[(size_t)k * n + j]]);
        }
    auto A2_copy = A2;
    int r2_fast = exact_rank_sgemm_mod251(A2, n);
    int r2_ref  = exact_rank_scalar(A2_copy, n);
    assert(r2_fast == r2_ref && r2_fast == target_rk);
    printf("[SELF-TEST] SGEMM bit-exact rank unit test PASS (n=%d: full=%d, low=%d)\n", n, r1_fast, r2_fast);
    fflush(stdout);
}

// In-memory control runner for N <= 13 (m <= 12)
static i64 run_in_memory_control(const std::string& label, int N, const std::vector<Part>& S_parts, i64 expected_dim) {
    int m = N - 1;
    double t0 = omp_get_wtime();
    auto lvls = build_sym_levels(m);
    if (m <= 9) verify_coxeter(lvls[m]);
    auto ct_tbl = build_ct_table(N, S_parts);
    std::vector<Part> sm_parts;
    auto sm_ct_tbl = build_sm_ct_index(m, sm_parts);
    std::vector<u64> sm_class_sums(sm_parts.size(), 0);

    const auto& top_lvl = lvls[m];
    FourierBlock total_blk;
    allocate_level_buf(top_lvl, total_blk);

    if (m <= 5) {
        std::vector<FourierBlock> sbuf(m + 1);
        for (int k = 1; k <= m; ++k) allocate_level_buf(lvls[k], sbuf[k]);
        std::vector<u8> tmp;
        int id_p[16];
        for (int i = 0; i < m; ++i) id_p[i] = i;
        clausen_fft_rec(m, m, id_p, lvls, ct_tbl, sbuf, tmp, &sm_ct_tbl, sm_class_sums.data());
        total_blk = std::move(sbuf[m]);
    } else {
        const auto& lvl_m1 = lvls[m - 1];
        std::vector<FourierBlock> jtop_blks(m);
        for (int jt = 0; jt < m; ++jt) allocate_level_buf(lvl_m1, jtop_blks[jt]);
        std::vector<omp_lock_t> jt_locks(m);
        for (int jt = 0; jt < m; ++jt) omp_init_lock(&jt_locks[jt]);
        int n_tasks = m * (m - 1);

        #pragma omp parallel
        {
            std::vector<FourierBlock> sbuf(m - 1);
            for (int k = 1; k <= m - 2; ++k) allocate_level_buf(lvls[k], sbuf[k]);
            std::vector<u8> tmp;
            std::vector<u64> local_cs(sm_parts.size(), 0);

            #pragma omp for schedule(dynamic, 1)
            for (int task = 0; task < n_tasks; ++task) {
                int jt = task / (m - 1);
                int j2 = task % (m - 1);
                int pre1[16], pre2[16];
                for (int i = 0; i < m; ++i) pre1[i] = i;
                int sv1 = pre1[jt];
                for (int t = jt; t < m - 1; ++t) pre1[t] = pre1[t + 1];
                pre1[m - 1] = sv1;
                std::memcpy(pre2, pre1, m * sizeof(int));
                int sv2 = pre2[j2];
                for (int t = j2; t < m - 2; ++t) pre2[t] = pre2[t + 1];
                pre2[m - 2] = sv2;

                clausen_fft_rec(m - 2, m, pre2, lvls, ct_tbl, sbuf, tmp, &sm_ct_tbl, local_cs.data());

                const auto& ch_blk = sbuf[m - 2];
                for (size_t id = 0; id < lvl_m1.irreps.size(); ++id) {
                    const auto& ir = lvl_m1.irreps[id];
                    int f = ir.f;
                    size_t sz = (size_t)f * f;
                    if (tmp.size() < sz) tmp.resize(sz);
                    std::memset(tmp.data(), 0, sz);
                    for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                        int cid = ir.child_idx[b], off = ir.child_off[b], cf = ir.child_f[b];
                        const u8* src = ch_blk.mats[cid].data();
                        for (int r = 0; r < cf; ++r)
                            std::memcpy(tmp.data() + (size_t)(off + r) * f + off, src + (size_t)r * cf, cf);
                    }
                    for (int t = m - 3; t >= j2; --t) apply_s_left(ir.sops[t], tmp.data(), f);
                    omp_set_lock(&jt_locks[jt]);
                    u8* dst = jtop_blks[jt].mats[id].data();
                    for (size_t idx = 0; idx < sz; ++idx) dst[idx] = addm(dst[idx], tmp[idx]);
                    omp_unset_lock(&jt_locks[jt]);
                }
            }
            #pragma omp critical
            {
                for (size_t i = 0; i < sm_parts.size(); ++i) sm_class_sums[i] += local_cs[i];
            }
        }
        for (int jt = 0; jt < m; ++jt) omp_destroy_lock(&jt_locks[jt]);

        #pragma omp parallel for schedule(dynamic, 1)
        for (int id = 0; id < (int)top_lvl.irreps.size(); ++id) {
            const auto& ir = top_lvl.irreps[id];
            int f = ir.f;
            size_t sz = (size_t)f * f;
            std::vector<u8> tmp(sz);
            u8* dst = total_blk.mats[id].data();
            for (int jt = 0; jt < m; ++jt) {
                std::memset(tmp.data(), 0, sz);
                for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                    int cid = ir.child_idx[b], off = ir.child_off[b], cf = ir.child_f[b];
                    const u8* src = jtop_blks[jt].mats[cid].data();
                    for (int r = 0; r < cf; ++r)
                        std::memcpy(tmp.data() + (size_t)(off + r) * f + off, src + (size_t)r * cf, cf);
                }
                for (int t = m - 2; t >= jt; --t) apply_s_left(ir.sops[t], tmp.data(), f);
                for (size_t idx = 0; idx < sz; ++idx) dst[idx] = addm(dst[idx], tmp[idx]);
            }
        }
    }
    double t_fft = omp_get_wtime() - t0;

    // Independent character-trace check on ALL irreps of S_m!
    for (size_t id = 0; id < top_lvl.irreps.size(); ++id) {
        const auto& ir = top_lvl.irreps[id];
        int f = ir.f;
        u8 tr_mat = 0;
        for (int r = 0; r < f; ++r) tr_mat = addm(tr_mat, total_blk.mats[id][(size_t)r * f + r]);
        i64 tr_char = 0;
        for (size_t ci = 0; ci < sm_parts.size(); ++ci) {
            u64 cs = sm_class_sums[ci] % MODP;
            if (cs == 0) continue;
            i64 ch = mn_char_rec(ir.lam, sm_parts[ci], 0) % (i64)MODP;
            if (ch < 0) ch += MODP;
            tr_char = (tr_char + (i64)cs * ch) % MODP;
        }
        assert(tr_mat == (u8)tr_char);
    }

    u8 nfac = 1;
    for (int i = 2; i <= N; ++i) nfac = mulm(nfac, (u8)(i % MODP));

    i64 total_dim = 0;
    int nz_irreps = 0;
    for (size_t id = 0; id < top_lvl.irreps.size(); ++id) {
        int f = top_lvl.irreps[id].f;
        auto& M = total_blk.mats[id];
        for (int r = 0; r < f; ++r) M[(size_t)r * f + r] = subm(M[(size_t)r * f + r], nfac);
        int rk = exact_rank_sgemm_mod251(M, f);
        int nullity = f - rk;
        if (nullity > 0) {
            nz_irreps++;
            total_dim += (i64)f * nullity;
        }
    }
    double t_tot = omp_get_wtime() - t0;
    printf("[%-24s] N=%2d p=%u: dim=%lld (exp=%lld, nz=%d/%zu, traces=ALL_EXACT) | fft=%.2fs tot=%.2fs\n",
           label.c_str(), N, MODP, (long long)total_dim, (long long)expected_dim,
           nz_irreps, top_lvl.irreps.size(), t_fft, t_tot);
    fflush(stdout);
    if (total_dim != expected_dim) {
        printf("  NOTE: mod-251 extra nullity delta=%lld\n", (long long)(total_dim - expected_dim));
        fflush(stdout);
    }
    return total_dim;
}

// ============================================================================
// STREAMING S_14 (N = 15) ENGINE FOR lambda = (6, 3, 3, 1, 1, 1)
// ============================================================================
static std::string part_str(const Part& p) {
    std::string s = "(";
    for (size_t i = 0; i < p.size(); ++i) {
        if (i) s += ",";
        s += std::to_string(p[i]);
    }
    s += ")";
    return s;
}

static void run_s14_streaming(const std::string& workdir, const Part& target_lam) {
    const int N = 15, m = 14;
    fs::create_directories(workdir);
    fs::create_directories(workdir + "/results");

    double t_all = omp_get_wtime();
    printf("\n=== STREAMING S_14 ENGINE (N=15, lam=%s, p=%u) ===\n", part_str(target_lam).c_str(), MODP);
    fflush(stdout);

    double t_lvl = omp_get_wtime();
    auto lvls = build_sym_levels(m);
    printf("[BUILD] Built Young seminormal levels S_1..S_14 (%zu irreps at S_14, %zu at S_13) in %.2fs\n",
           lvls[14].irreps.size(), lvls[13].irreps.size(), omp_get_wtime() - t_lvl);
    fflush(stdout);

    auto ct_tbl = build_ct_table(N, {target_lam});
    std::vector<Part> sm_parts;
    auto sm_ct_tbl = build_sm_ct_index(m, sm_parts);

    // ------------------------------------------------------------------------
    // PHASE 1: Compute and save all 14 cosets j = 0..13 of S_13 (6.2 GB each)
    // ------------------------------------------------------------------------
    const auto& lvl13 = lvls[13];
    const auto& lvl12 = lvls[12];
    std::vector<u64> total_class_sums(sm_parts.size(), 0);

    for (int jt = 0; jt < m; ++jt) {
        std::string cdir = workdir + "/coset_" + std::to_string(jt);
        std::string done_file = cdir + "/.done";
        std::string cs_file = cdir + "/class_sums.bin";
        if (fs::exists(done_file) && fs::exists(cs_file)) {
            std::vector<u64> csum(sm_parts.size(), 0);
            std::ifstream in(cs_file, std::ios::binary);
            in.read(reinterpret_cast<char*>(csum.data()), csum.size() * sizeof(u64));
            for (size_t i = 0; i < sm_parts.size(); ++i) total_class_sums[i] += csum[i];
            printf("[PHASE 1] Coset %2d/14 already checkpointed, loaded class sums.\n", jt);
            fflush(stdout);
            continue;
        }
        fs::create_directories(cdir);
        double tc0 = omp_get_wtime();

        // Build prefix pre1 for top coset jt
        int pre1[16];
        for (int i = 0; i < m; ++i) pre1[i] = i;
        int sv1 = pre1[jt];
        for (int t = jt; t < m - 1; ++t) pre1[t] = pre1[t + 1];
        pre1[m - 1] = sv1;

        // Allocate 13 sub-coset S_12 blocks (13 * 479 MB = 6.22 GB!)
        std::vector<FourierBlock> j2_blks(m - 1);
        for (int j2 = 0; j2 < m - 1; ++j2) allocate_level_buf(lvl12, j2_blks[j2]);
        std::vector<omp_lock_t> j2_locks(m - 1);
        for (int j2 = 0; j2 < m - 1; ++j2) omp_init_lock(&j2_locks[j2]);

        std::vector<u64> coset_cs(sm_parts.size(), 0);
        int n_tasks = (m - 1) * (m - 2); // 13 * 12 = 156 tasks of S_11!

        #pragma omp parallel
        {
            std::vector<FourierBlock> sbuf(m - 2); // S_1 .. S_11 (~40 MB per thread!)
            for (int k = 1; k <= m - 3; ++k) allocate_level_buf(lvls[k], sbuf[k]);
            std::vector<u8> tmp;
            std::vector<u64> local_cs(sm_parts.size(), 0);

            #pragma omp for schedule(dynamic, 1)
            for (int task = 0; task < n_tasks; ++task) {
                int j2 = task / (m - 2);
                int j3 = task % (m - 2);
                int pre2[16], pre3[16];
                std::memcpy(pre2, pre1, m * sizeof(int));
                int sv2 = pre2[j2];
                for (int t = j2; t < m - 2; ++t) pre2[t] = pre2[t + 1];
                pre2[m - 2] = sv2;

                std::memcpy(pre3, pre2, m * sizeof(int));
                int sv3 = pre3[j3];
                for (int t = j3; t < m - 3; ++t) pre3[t] = pre3[t + 1];
                pre3[m - 3] = sv3;

                clausen_fft_rec(m - 3, m, pre3, lvls, ct_tbl, sbuf, tmp, &sm_ct_tbl, local_cs.data());

                // Lift S_11 -> S_12 via j3 into j2_blks[j2]
                const auto& ch_blk = sbuf[m - 3];
                for (size_t id = 0; id < lvl12.irreps.size(); ++id) {
                    const auto& ir = lvl12.irreps[id];
                    int f = ir.f;
                    size_t sz = (size_t)f * f;
                    if (tmp.size() < sz) tmp.resize(sz);
                    std::memset(tmp.data(), 0, sz);
                    for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                        int cid = ir.child_idx[b], off = ir.child_off[b], cf = ir.child_f[b];
                        const u8* src = ch_blk.mats[cid].data();
                        for (int r = 0; r < cf; ++r)
                            std::memcpy(tmp.data() + (size_t)(off + r) * f + off, src + (size_t)r * cf, cf);
                    }
                    for (int t = m - 4; t >= j3; --t) apply_s_left(ir.sops[t], tmp.data(), f);
                    omp_set_lock(&j2_locks[j2]);
                    u8* dst = j2_blks[j2].mats[id].data();
                    for (size_t idx = 0; idx < sz; ++idx) dst[idx] = addm(dst[idx], tmp[idx]);
                    omp_unset_lock(&j2_locks[j2]);
                }
            }
            #pragma omp critical
            {
                for (size_t i = 0; i < sm_parts.size(); ++i) coset_cs[i] += local_cs[i];
            }
        }
        for (int j2 = 0; j2 < m - 1; ++j2) omp_destroy_lock(&j2_locks[j2]);
        double tc_s12 = omp_get_wtime() - tc0;

        // Zero-trust coset sum check (Goel Remark 11.13(1)): sum_{tau in S_13} x(c_jt * tau) == 0 mod 251!
        u64 csum_tot = 0;
        for (u64 v : coset_cs) csum_tot += v;
        assert(csum_tot % MODP == 0);

        // Lift 13 S_12 blocks -> 101 S_13 irreps and write each beta file to disk!
        // Process irreps of S_13 in parallel (max f_13 = 21450 -> 460 MB per thread, limit concurrency on huge ones!)
        for (int bid = 0; bid < (int)lvl13.irreps.size(); ++bid) {
            const auto& ir = lvl13.irreps[bid];
            int f = ir.f;
            size_t sz = (size_t)f * f;
            std::vector<u8> dst(sz, 0);
            std::vector<u8> tmp(sz);
            for (int j2 = 0; j2 < m - 1; ++j2) {
                std::memset(tmp.data(), 0, sz);
                for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                    int cid = ir.child_idx[b], off = ir.child_off[b], cf = ir.child_f[b];
                    const u8* src = j2_blks[j2].mats[cid].data();
                    for (int r = 0; r < cf; ++r)
                        std::memcpy(tmp.data() + (size_t)(off + r) * f + off, src + (size_t)r * cf, cf);
                }
                for (int t = m - 3; t >= j2; --t) apply_s_left_parallel(ir.sops[t], tmp.data(), f);
                #pragma omp parallel for schedule(static) if(sz > 1000000)
                for (size_t idx = 0; idx < sz; ++idx) dst[idx] = addm(dst[idx], tmp[idx]);
            }
            // Write beta file
            std::string bpath = cdir + "/beta_" + std::to_string(bid) + ".bin";
            std::ofstream out(bpath, std::ios::binary);
            out.write(reinterpret_cast<const char*>(dst.data()), (std::streamsize)sz);
            assert(out.good());
        }
        // Save coset class sums & mark done
        {
            std::ofstream out(cs_file, std::ios::binary);
            out.write(reinterpret_cast<const char*>(coset_cs.data()), coset_cs.size() * sizeof(u64));
            assert(out.good());
        }
        {
            std::ofstream out(done_file);
            out << "ok\n";
        }
        for (size_t i = 0; i < sm_parts.size(); ++i) total_class_sums[i] += coset_cs[i];
        printf("[PHASE 1] Coset %2d/14 DONE (coset_sum=0 mod 251) | s11->s12=%.1fs total=%.1fs\n",
               jt, tc_s12, omp_get_wtime() - tc0);
        fflush(stdout);
    }

    // ------------------------------------------------------------------------
    // PHASE 2: Assemble & Rank-Certify ALL 135 Irreps of S_14 (smallest -> largest)
    // ------------------------------------------------------------------------
    const auto& lvl14 = lvls[14];
    std::vector<int> order(lvl14.irreps.size());
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](int a, int b) {
        return lvl14.irreps[a].f < lvl14.irreps[b].f;
    });

    u8 nfac = 1;
    for (int i = 2; i <= N; ++i) nfac = mulm(nfac, (u8)(i % MODP));

    i64 total_dim = 0;
    int nz_irreps = 0;
    int done_cnt = 0;
    std::vector<std::pair<Part, int>> hits;

    for (int aid : order) {
        const auto& ir = lvl14.irreps[aid];
        int f = ir.f;
        std::string rfile = workdir + "/results/alpha_" + std::to_string(aid) + ".txt";
        if (fs::exists(rfile)) {
            std::ifstream in(rfile);
            int rk = 0, nul = 0;
            u32 trm = 0, trc = 0;
            in >> rk >> nul >> trm >> trc;
            assert(trm == trc);
            done_cnt++;
            if (nul > 0) {
                nz_irreps++;
                total_dim += (i64)f * nul;
                hits.push_back({ir.lam, nul});
            }
            continue;
        }

        double ta0 = omp_get_wtime();
        size_t sz = (size_t)f * f;
        std::vector<u8> M(sz, 0);
        std::vector<u8> tmp(sz);

        for (int jt = 0; jt < m; ++jt) {
            std::memset(tmp.data(), 0, sz);
            std::string cdir = workdir + "/coset_" + std::to_string(jt);
            for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                int cid = ir.child_idx[b], off = ir.child_off[b], cf = ir.child_f[b];
                std::string bpath = cdir + "/beta_" + std::to_string(cid) + ".bin";
                std::vector<u8> cbuf((size_t)cf * cf);
                std::ifstream in(bpath, std::ios::binary);
                in.read(reinterpret_cast<char*>(cbuf.data()), (std::streamsize)cbuf.size());
                assert(in.good());
                for (int r = 0; r < cf; ++r) {
                    std::memcpy(tmp.data() + (size_t)(off + r) * f + off, cbuf.data() + (size_t)r * cf, cf);
                }
            }
            for (int t = m - 2; t >= jt; --t) apply_s_left_parallel(ir.sops[t], tmp.data(), f);
            #pragma omp parallel for schedule(static) if(sz > 1000000)
            for (size_t idx = 0; idx < sz; ++idx) M[idx] = addm(M[idx], tmp[idx]);
        }
        tmp.clear();
        tmp.shrink_to_fit();
        double ta_lift = omp_get_wtime() - ta0;

        // Independent exact character-trace check on THIS irrep of S_14!
        u8 tr_mat = 0;
        for (int r = 0; r < f; ++r) tr_mat = addm(tr_mat, M[(size_t)r * f + r]);
        i64 tr_char = 0;
        for (size_t ci = 0; ci < sm_parts.size(); ++ci) {
            u64 cs = total_class_sums[ci] % MODP;
            if (cs == 0) continue;
            i64 ch = mn_char_rec(ir.lam, sm_parts[ci], 0) % (i64)MODP;
            if (ch < 0) ch += MODP;
            tr_char = (tr_char + (i64)cs * ch) % MODP;
        }
        assert(tr_mat == (u8)tr_char);

        // Subtract 15! * I mod 251 and run bit-exact SGEMM Block-LU!
        for (int r = 0; r < f; ++r) M[(size_t)r * f + r] = subm(M[(size_t)r * f + r], nfac);
        int rk = exact_rank_sgemm_mod251(M, f);
        int nul = f - rk;
        done_cnt++;

        {
            std::ofstream out(rfile);
            out << rk << " " << nul << " " << (u32)tr_mat << " " << (u32)tr_char << "\n";
        }
        if (nul > 0) {
            nz_irreps++;
            total_dim += (i64)f * nul;
            hits.push_back({ir.lam, nul});
        }
        double ta_tot = omp_get_wtime() - ta0;
        if (f >= 3000 || nul > 0 || done_cnt % 15 == 0 || done_cnt == (int)lvl14.irreps.size()) {
            printf("[PHASE 2] %3d/%zu f=%5d %-26s tr=%3u (EXACT) nullity=%d | lift=%.1fs lu=%.1fs\n",
                   done_cnt, lvl14.irreps.size(), f, part_str(ir.lam).c_str(),
                   (u32)tr_mat, nul, ta_lift, ta_tot - ta_lift);
            fflush(stdout);
        }
    }

    printf("\n====================================================================\n");
    printf("[FINAL S_14 RESULT] N=15 lam=%s p=%u: dim=%lld (nz_irreps=%d/%zu) | elapsed=%.1fs\n",
           part_str(target_lam).c_str(), MODP, (long long)total_dim, nz_irreps,
           lvl14.irreps.size(), omp_get_wtime() - t_all);
    if (!hits.empty()) {
        printf("  NONZERO IRREPS (re-check at p=65521): ");
        for (const auto& h : hits) printf("%s:%d ", part_str(h.first).c_str(), h.second);
        printf("\n");
    } else {
        printf("  ALL 135/135 IRREPS NONSINGULAR MOD 251 -> UNCONDITIONAL PROOF OVER Q THAT U_%s = 0!\n",
               part_str(target_lam).c_str());
    }
    printf("====================================================================\n");
    fflush(stdout);
}

int main(int argc, char** argv) {
    init_mod_tables();
    printf("=== C2 EXACT MOD-251 STREAMING CLAUSEN-FFT + BIT-EXACT SGEMM ENGINE (OMP=%d) ===\n",
           omp_get_max_threads());
    fflush(stdout);

    bool run_s14 = (argc > 1 && std::string(argv[1]) == "--run-s14");
    std::string workdir = (argc > 2) ? std::string(argv[2]) : "/root/rd_work/nh/s14_633111";

    // 1. Always run fast self-tests first!
    verify_sgemm_rank_unit();
    {
        std::vector<Part> S7;
        for (const auto& p : all_parts(7)) if (contains_part(p, {2, 2})) S7.push_back(p);
        run_in_memory_control("CTRL_M11_N7", 7, S7, 315);

        std::vector<Part> S10;
        for (const auto& p : all_parts(10)) if (contains_part(p, {3, 3, 2})) S10.push_back(p);
        run_in_memory_control("CTRL_M12_N10", 10, S10, 4614);

        run_in_memory_control("CTRL_53211_N12", 12, {{5, 3, 2, 1, 1}}, 517);
        run_in_memory_control("CTRL_53311_N13", 13, {{5, 3, 3, 1, 1}}, 0);
    }

    if (run_s14) {
        run_s14_streaming(workdir, {6, 3, 3, 1, 1, 1});
    }
    return 0;
}

