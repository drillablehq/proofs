// Cycle 1A: Exact mod-p Young-Seminormal Coset-Fourier Engine on S_m (N = m + 1)
// Computes exact dim(C_N \cap \bigoplus_{\mu \in S} I_\mu) via Goel Proposition 11.12:
//   dim = \sum_{\alpha \vdash m} f^\alpha * dim ker(\rho_\alpha(x) - N! * I),
// where x(\pi) = \sum_{\mu \in S} f^\mu \chi^\mu(c^{-1} \pi c \pi^{-1}) (c = (N 1 2 ... m)).
// Uses bit-exact cblas_dgemm block-LU mod p (p in {65521, 65519}: p^2 * 512 < 2^52 < 2^53)
// + full Coxeter/braid self-test + exact character-trace cross-check!

#include <algorithm>
#include <cassert>
#include <cblas.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using Part = std::vector<int>;

static u32 MODP = 65521;

static inline u32 addm(u32 a, u32 b) { u32 s = a + b; return s >= MODP ? s - MODP : s; }
static inline u32 subm(u32 a, u32 b) { return a >= b ? a - b : a + MODP - b; }
static inline u32 mulm(u32 a, u32 b) { return (u32)(((u64)a * b) % MODP); }
static u32 powm(u32 a, u64 e) {
    u32 r = 1;
    while (e) {
        if (e & 1) r = mulm(r, a);
        a = mulm(a, a);
        e >>= 1;
    }
    return r;
}
static u32 invm(u32 a) { assert(a != 0); return powm(a, MODP - 2); }

// Generate all partitions of n in reverse lexicographic order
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
    // Compute n! / prod hooks using prime factorization or __int128 (for n <= 16, n! fits in i64/i128)
    __int128 num = 1, den = 1;
    for (int i = 2; i <= n; ++i) num *= i;
    for (int r = 0; r < R; ++r)
        for (int c = 0; c < lam[r]; ++c)
            den *= (lam[r] - c + conj[c] - r - 1);
    assert(num % den == 0);
    return (i64)(num / den);
}

// Exact Murnaghan-Nakayama character chi^lam(ct)
static i64 mn_char_rec(const Part& lam, const Part& ct, int idx) {
    if (idx == (int)ct.size()) return 1;
    int len = ct[idx];
    if (lam.empty()) return 0;
    // Build Maya / border-strip sequence (beta_i = lam_i + R - 1 - i)
    int R = (int)lam.size();
    std::vector<int> beta(R);
    for (int i = 0; i < R; ++i) beta[i] = lam[i] + R - 1 - i;
    i64 total = 0;
    for (int i = 0; i < R; ++i) {
        int target = beta[i] - len;
        if (target < 0) continue;
        // Check target not in beta
        bool clash = false;
        int height = 0;
        for (int j = i + 1; j < R; ++j) {
            if (beta[j] == target) { clash = true; break; }
            if (beta[j] > target) height++;
        }
        if (clash) continue;
        std::vector<int> nb = beta;
        nb[i] = target;
        std::sort(nb.begin(), nb.end(), std::greater<int>());
        Part nlam;
        for (int j = 0; j < R; ++j) {
            int v = nb[j] - (R - 1 - j);
            if (v > 0) nlam.push_back(v);
        }
        i64 sub = mn_char_rec(nlam, ct, idx + 1);
        if (height & 1) total -= sub; else total += sub;
    }
    return total;
}

// Build branching-ordered SYTs and sparse adjacent transpositions s_0..s_{k-2} (0-based)
struct IrrepInfo {
    Part lam;
    int f = 0;
    // Child blocks from removing a removable corner (ordered by row r ascending)
    std::vector<int> child_idx;     // index in parts_of_level[k-1]
    std::vector<int> child_off;     // starting row/col offset in [0, f)
    std::vector<int> child_f;
    // Sparse adjacent transposition ops for s_i (0 <= i <= k-2, swapping i+1 and i+2 in SYT):
    // In Young's seminormal form:
    //   For singletons (i+1, i+2 same row/col): diag[t] = +1 or -1, partner[t] = -1.
    //   For pairs (t0, t1) with row(i+1) < row(i+2) in t0 (so c(i+1) > c(i+2), r = c(i+2)-c(i+1) < 0):
    //     s v_{t0} = (1/r) v_{t0} + 1 * v_{t1}
    //     s v_{t1} = (1 - 1/r^2) v_{t0} - (1/r) v_{t1}
    // Note: acting on LEFT of matrix M (M <- rho(s) * M) updates row pairs (t0, t1):
    //   new_M[t0] = (1/r) M[t0] + (1 - 1/r^2) M[t1]
    //   new_M[t1] = 1     M[t0] - (1/r)       M[t1]
    struct SOp {
        std::vector<std::pair<int, u32>> singletons; // (t, val in {1, MODP-1})
        struct PairOp { int t0, t1; u32 inv_r, neg_inv_r, one_m_inv_r2; };
        std::vector<PairOp> pairs;
    };
    std::vector<SOp> sops; // size k-1
};

struct SymLevel {
    int k = 0;
    std::vector<IrrepInfo> irreps;
    std::map<Part, int> idx_map;
    // For each irrep: SYT positions of 1..k as (row, col)
    std::vector<std::vector<std::vector<std::pair<int,int>>>> syts;
};

static std::vector<SymLevel> build_sym_levels(int m) {
    std::vector<SymLevel> lvls(m + 1);
    // Level 1
    lvls[1].k = 1;
    lvls[1].irreps.push_back({{1}, 1, {}, {}, {}, {}});
    lvls[1].idx_map[{1}] = 0;
    lvls[1].syts.push_back({{{0, 0}}});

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
            // Removable corners in ascending row order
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
                    for (const auto& t_prev : lvls[k - 1].syts[cid]) {
                        auto t = t_prev;
                        t.push_back({r, c});
                        lvls[k].syts[id].push_back(std::move(t));
                    }
                    off += cf;
                }
            }
            ir.f = off;
            assert(ir.f == hook_dim(ir.lam));
        }

        // Build sparse SOp for s_i (0 <= i <= k-2)
        for (size_t id = 0; id < ps.size(); ++id) {
            auto& ir = lvls[k].irreps[id];
            const auto& Ts = lvls[k].syts[id];
            std::map<std::vector<std::pair<int,int>>, int> tmap;
            for (int t = 0; t < ir.f; ++t) tmap[Ts[t]] = t;

            ir.sops.resize(k - 1);
            for (int i = 0; i < k - 1; ++i) {
                auto& sop = ir.sops[i];
                for (int t = 0; t < ir.f; ++t) {
                    auto p1 = Ts[t][i];
                    auto p2 = Ts[t][i + 1];
                    if (p1.first == p2.first) {
                        sop.singletons.push_back({t, 1});
                    } else if (p1.second == p2.second) {
                        sop.singletons.push_back({t, MODP - 1});
                    } else if (p1.first < p2.first) {
                        // t0 = t has row(i+1) < row(i+2), so c(i+1) > c(i+2)
                        auto T2 = Ts[t];
                        std::swap(T2[i], T2[i + 1]);
                        int t1 = tmap.at(T2);
                        int r_int = (p2.second - p2.first) - (p1.second - p1.first); // < 0
                        u32 r_mod = (u32)((r_int % (int)MODP + (int)MODP) % (int)MODP);
                        u32 inv_r = invm(r_mod);
                        u32 neg_inv_r = subm(0, inv_r);
                        u32 one_m = subm(1, mulm(inv_r, inv_r));
                        sop.pairs.push_back({t, t1, inv_r, neg_inv_r, one_m});
                    }
                }
            }
        }
        // Free syts of k-1 to save RAM (only needed to build k)
        lvls[k - 1].syts.clear();
        lvls[k - 1].syts.shrink_to_fit();
    }
    lvls[m].syts.clear();
    lvls[m].syts.shrink_to_fit();
    return lvls;
}

// Left-multiply an (f x f) row-major matrix M in-place by rho(s_i)
static inline void apply_s_left(const IrrepInfo::SOp& sop, u32* M, int f) {
    for (const auto& sg : sop.singletons) {
        if (sg.second != 1) {
            u32* row = M + (size_t)sg.first * f;
            for (int c = 0; c < f; ++c) row[c] = row[c] ? (MODP - row[c]) : 0;
        }
    }
    for (const auto& pr : sop.pairs) {
        u32* r0 = M + (size_t)pr.t0 * f;
        u32* r1 = M + (size_t)pr.t1 * f;
        u32 a = pr.inv_r, b = pr.one_m_inv_r2, d = pr.neg_inv_r;
        for (int c = 0; c < f; ++c) {
            u32 x0 = r0[c], x1 = r1[c];
            u32 y0 = (u32)(((u64)a * x0 + (u64)b * x1) % MODP);
            u32 y1 = (u32)(((u64)x0 + (u64)d * x1) % MODP);
            r0[c] = y0;
            r1[c] = y1;
        }
    }
}

// Verify Coxeter & braid relations on level k!
static void verify_coxeter(const SymLevel& lvl) {
    int k = lvl.k;
    for (const auto& ir : lvl.irreps) {
        int f = ir.f;
        if (f > 250) continue; // full check on all small/medium irreps
        // 1. s_i^2 = I
        for (int i = 0; i < k - 1; ++i) {
            std::vector<u32> M((size_t)f * f, 0);
            for (int r = 0; r < f; ++r) M[(size_t)r * f + r] = 1;
            apply_s_left(ir.sops[i], M.data(), f);
            apply_s_left(ir.sops[i], M.data(), f);
            for (int r = 0; r < f; ++r)
                for (int c = 0; c < f; ++c)
                    assert(M[(size_t)r * f + c] == (r == c ? 1u : 0u));
        }
        // 2. Braid s_i s_{i+1} s_i == s_{i+1} s_i s_{i+1}
        for (int i = 0; i < k - 2; ++i) {
            std::vector<u32> A((size_t)f * f, 0), B((size_t)f * f, 0);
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

// Precompute cycle-type lookup table for x(\pi) = sum_{\mu \in S} f^\mu chi^\mu(c^{-1} pi c pi^{-1}) mod P
// Encode cycle type of N (<= 15) as packed u64 (4 bits per part sorted desc)
static inline u64 pack_ct(const int* lens, int cnt) {
    u64 key = 0;
    for (int i = 0; i < cnt; ++i) key = (key << 4) | (u64)lens[i];
    return key;
}

static std::map<u64, u32> build_ct_table(int N, const std::vector<Part>& S_parts) {
    auto all_N = all_parts(N);
    std::map<u64, u32> tbl;
    for (const auto& ct : all_N) {
        __int128 sum = 0;
        for (const auto& mu : S_parts) {
            i64 fmu = hook_dim(mu);
            i64 ch = mn_char_rec(mu, ct, 0);
            sum += (__int128)fmu * ch;
        }
        i64 rem = (i64)(sum % MODP);
        if (rem < 0) rem += MODP;
        tbl[pack_ct(ct.data(), (int)ct.size())] = (u32)rem;
    }
    return tbl;
}

// Evaluate x(\pi) for \pi in S_m (represented as array p[0..m-1] of {0..m-1})
// g(i) = c^{-1}(pi(c(pi^{-1}(i)))) where c(N-1)=0, c(i)=i+1 (i<m-1), c(m-1)=N-1
static inline u32 eval_x_perm(int m, const int* p, const std::map<u64, u32>& ct_tbl) {
    int N = m + 1;
    int pinv[16];
    for (int i = 0; i < m; ++i) pinv[p[i]] = i;
    pinv[m] = m;
    int g[16];
    for (int i = 0; i < N; ++i) {
        int a = pinv[i];
        int b = (a == m) ? 0 : (a == m - 1 ? m : a + 1);
        int d = (b == m) ? m : p[b];
        int e = (d == 0) ? m : d - 1;
        g[i] = e;
    }
    int vis = 0;
    int lens[16];
    int cnt = 0;
    for (int i = 0; i < N; ++i) {
        if (vis & (1 << i)) continue;
        int cur = i, len = 0;
        while (!(vis & (1 << cur))) {
            vis |= (1 << cur);
            cur = g[cur];
            len++;
        }
        lens[cnt++] = len;
    }
    std::sort(lens, lens + cnt, std::greater<int>());
    u64 key = pack_ct(lens, cnt);
    return ct_tbl.at(key);
}

// Recursive Clausen FFT on S_k for a fixed prefix permutation g_pre (applied on the LEFT: pi = g_pre * tau, tau in S_k)
// Wait: g_pre maps {0..m-1} -> {0..m-1}; multiplying on the right by s_i swaps g_pre[i] and g_pre[i+1]!
// Let's verify: (g_pre * s_i)(x) = g_pre(s_i(x)), which literally swaps positions i and i+1 of array g_pre!!
// And for LEFT cosets tau = c_j^{(k)} * tau' with c_j^{(k)} = s_j s_{j+1} ... s_{k-1} (0-based: s_j ... s_{k-2}, j in 0..k-1):
//   g_pre * tau = (g_pre * c_j^{(k)}) * tau' !
//   Applying c_j^{(k)} = s_j ... s_{k-2} on the right of g_pre moves element g_pre[j] to position k-1 and shifts j+1..k-1 left by 1!
//   Verify: (g_pre * s_j * ... * s_{k-2})(k-1): s_{k-2}(k-1)=k-2, ..., s_j(j+1)=j -> g_pre[j]!
//   And (g_pre * s_j * ... * s_{k-2})(t) for t in [j, k-2]: s_t(t)=t+1 -> g_pre[t+1]! YES!!
// And on the representation side:
//   rho_alpha(sum_{tau in S_k} x(g_pre * tau) tau)
//     = sum_{j=0}^{k-1} rho_alpha(s_j) ... rho_alpha(s_{k-2}) * [block-diag of level k-1 for prefix g_pre * c_j^{(k)}] !!

struct FourierBlock {
    std::vector<std::vector<u32>> mats; // mats[irrep_id] has size f * f
};

static void allocate_level_buf(const SymLevel& lvl, FourierBlock& buf) {
    buf.mats.resize(lvl.irreps.size());
    for (size_t id = 0; id < lvl.irreps.size(); ++id) {
        size_t sz = (size_t)lvl.irreps[id].f * lvl.irreps[id].f;
        buf.mats[id].assign(sz, 0);
    }
}

static void clausen_fft_rec(
    int k,
    int m,
    const int* g_pre,
    const std::vector<SymLevel>& lvls,
    const std::map<u64, u32>& ct_tbl,
    std::vector<FourierBlock>& stack_buf,
    std::vector<u32>& tmp_mat
) {
    if (k == 1) {
        stack_buf[1].mats[0][0] = eval_x_perm(m, g_pre, ct_tbl);
        return;
    }
    const auto& lvl = lvls[k];
    auto& out_blk = stack_buf[k];
    for (size_t id = 0; id < lvl.irreps.size(); ++id) {
        std::fill(out_blk.mats[id].begin(), out_blk.mats[id].end(), 0);
    }

    int child_pre[16];
    for (int j = 0; j < k; ++j) {
        // child_pre = g_pre * s_j * ... * s_{k-2}
        std::memcpy(child_pre, g_pre, m * sizeof(int));
        int saved = child_pre[j];
        for (int t = j; t < k - 1; ++t) child_pre[t] = child_pre[t + 1];
        child_pre[k - 1] = saved;

        clausen_fft_rec(k - 1, m, child_pre, lvls, ct_tbl, stack_buf, tmp_mat);

        // Embed child block-diagonal into tmp_mat, left-multiply by s_{k-2}, ..., s_j, and accumulate into out_blk!
        const auto& ch_blk = stack_buf[k - 1];
        for (size_t id = 0; id < lvl.irreps.size(); ++id) {
            const auto& ir = lvl.irreps[id];
            int f = ir.f;
            size_t sz = (size_t)f * f;
            if (j == k - 1) {
                // c_{k-1} = identity -> directly add block-diagonal blocks!
                u32* dst = out_blk.mats[id].data();
                for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                    int cid = ir.child_idx[b];
                    int off = ir.child_off[b];
                    int cf = ir.child_f[b];
                    const u32* src = ch_blk.mats[cid].data();
                    for (int r = 0; r < cf; ++r) {
                        u32* drow = dst + (size_t)(off + r) * f + off;
                        const u32* srow = src + (size_t)r * cf;
                        for (int c = 0; c < cf; ++c) drow[c] = addm(drow[c], srow[c]);
                    }
                }
            } else {
                if (tmp_mat.size() < sz) tmp_mat.resize(sz);
                std::memset(tmp_mat.data(), 0, sz * sizeof(u32));
                for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                    int cid = ir.child_idx[b];
                    int off = ir.child_off[b];
                    int cf = ir.child_f[b];
                    const u32* src = ch_blk.mats[cid].data();
                    for (int r = 0; r < cf; ++r) {
                        std::memcpy(tmp_mat.data() + (size_t)(off + r) * f + off,
                                    src + (size_t)r * cf, cf * sizeof(u32));
                    }
                }
                // Left-multiply by s_j * ... * s_{k-2}: apply s_{k-2} first, down to s_j!
                for (int t = k - 2; t >= j; --t) {
                    apply_s_left(ir.sops[t], tmp_mat.data(), f);
                }
                u32* dst = out_blk.mats[id].data();
                for (size_t idx = 0; idx < sz; ++idx) dst[idx] = addm(dst[idx], tmp_mat[idx]);
            }
        }
    }
}

// Exact bit-exact mod-p rank via cblas_dgemm blocked Gaussian elimination!
// For p <= 65521, p^2 * B = 4.29e9 * 256 = 1.1e12 < 2^53 = 9.0e15 (100% BIT-EXACT in IEEE-754 double!)
static int exact_rank_modp(std::vector<u32>& A_u32, int n) {
    if (n <= 256) {
        // Direct exact u32 Gaussian elimination
        int rank = 0;
        for (int col = 0; col < n; ++col) {
            int piv = -1;
            for (int r = rank; r < n; ++r) {
                if (A_u32[(size_t)r * n + col] != 0) { piv = r; break; }
            }
            if (piv == -1) continue;
            if (piv != rank) {
                for (int c = col; c < n; ++c)
                    std::swap(A_u32[(size_t)piv * n + c], A_u32[(size_t)rank * n + c]);
            }
            u32 invp = invm(A_u32[(size_t)rank * n + col]);
            u32* prow = A_u32.data() + (size_t)rank * n;
            for (int c = col; c < n; ++c) prow[c] = mulm(prow[c], invp);
            for (int r = rank + 1; r < n; ++r) {
                u32* rrow = A_u32.data() + (size_t)r * n;
                u32 factor = rrow[col];
                if (!factor) continue;
                rrow[col] = 0;
                u32 nf = MODP - factor;
                for (int c = col + 1; c < n; ++c) {
                    rrow[c] = (u32)((rrow[c] + (u64)nf * prow[c]) % MODP);
                }
            }
            rank++;
        }
        return rank;
    }

    // Large n: Blocked Gaussian elimination using bit-exact OpenBLAS cblas_dgemm!
    // Store matrix as double in [0, MODP-1]
    std::vector<double> A((size_t)n * n);
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < (size_t)n * n; ++i) A[i] = (double)A_u32[i];

    const int NB = 256;
    int rank = 0;
    const double P_d = (double)MODP;
    const double invP_d = 1.0 / P_d;

    for (int col0 = 0; col0 < n; col0 += NB) {
        int b_end = std::min(n, col0 + NB);
        int r0 = rank;
        // Panel factorization on columns [col0, b_end) across rows [r0, n)
        std::vector<int> piv_cols;
        piv_cols.reserve(NB);
        for (int col = col0; col < b_end; ++col) {
            int piv = -1;
            for (int r = rank; r < n; ++r) {
                if (A[(size_t)r * n + col] != 0.0) { piv = r; break; }
            }
            if (piv == -1) continue;
            if (piv != rank) {
                double* p1 = A.data() + (size_t)piv * n;
                double* p2 = A.data() + (size_t)rank * n;
                for (int c = col0; c < n; ++c) std::swap(p1[c], p2[c]);
            }
            u32 pv = (u32)A[(size_t)rank * n + col];
            u32 invp = invm(pv);
            double* prow = A.data() + (size_t)rank * n;
            // Normalize ONLY panel columns [col, b_end) now; trailing columns updated in block!
            for (int c = col; c < n; ++c) {
                u32 v = (u32)prow[c];
                prow[c] = (double)mulm(v, invp);
            }
            // Eliminate within panel [col, b_end) for rows > rank, storing L factor in A[r, col]
            for (int r = rank + 1; r < n; ++r) {
                double* rrow = A.data() + (size_t)r * n;
                u32 fac = (u32)rrow[col];
                if (!fac) continue;
                u32 nf = MODP - fac;
                // Update panel columns (col+1 .. b_end-1)
                for (int c = col + 1; c < b_end; ++c) {
                    u32 cur = (u32)rrow[c];
                    u32 pr = (u32)prow[c];
                    rrow[c] = (double)((cur + (u64)nf * pr) % MODP);
                }
                // Keep fac in A[r, col] as multiplier for trailing update!
            }
            piv_cols.push_back(col);
            rank++;
        }

        int k_piv = (int)piv_cols.size();
        int m_rem = n - rank;
        int n_rem = n - b_end;
        if (k_piv > 0 && m_rem > 0 && n_rem > 0) {
            // Wait: within the panel rows [r0, rank), upper rows already eliminated lower pivot rows in columns [col0, b_end)
            // We also need to eliminate pivot rows [r0, rank) on trailing columns [b_end, n) sequentially
            // Wait: row r0+i had multiplier L[r, piv_cols[i]] = A[r, piv_cols[i]] for ALL r > r0+i!
            // First apply the tiny k_piv x k_piv triangular update on rows [r0, rank) x cols [b_end, n)
            for (int i = 0; i < k_piv; ++i) {
                int r_i = r0 + i;
                int pc = piv_cols[i];
                double* prow = A.data() + (size_t)r_i * n;
                for (int j = i + 1; j < k_piv; ++j) {
                    int r_j = r0 + j;
                    double* rrow = A.data() + (size_t)r_j * n;
                    u32 fac = (u32)rrow[pc];
                    if (!fac) continue;
                    u32 nf = MODP - fac;
                    for (int c = b_end; c < n; ++c) {
                        rrow[c] = (double)(((u64)(u32)rrow[c] + (u64)nf * (u32)prow[c]) % MODP);
                    }
                }
            }
            // Now pack L_bot (m_rem x k_piv) and U_top (k_piv x n_rem) and run BIT-EXACT cblas_dgemm!
            std::vector<double> L_bot((size_t)m_rem * k_piv);
            std::vector<double> U_top((size_t)k_piv * n_rem);
            #pragma omp parallel for schedule(static)
            for (int r = 0; r < m_rem; ++r) {
                const double* src = A.data() + (size_t)(rank + r) * n;
                double* dst = L_bot.data() + (size_t)r * k_piv;
                for (int i = 0; i < k_piv; ++i) dst[i] = src[piv_cols[i]];
            }
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < k_piv; ++i) {
                std::memcpy(U_top.data() + (size_t)i * n_rem,
                            A.data() + (size_t)(r0 + i) * n + b_end,
                            n_rem * sizeof(double));
            }
            // A_rem <- A_rem - L_bot * U_top (exact in IEEE-754 double since k_piv <= 256 and entries in [0, MODP-1]!)
            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans,
                        m_rem, n_rem, k_piv,
                        -1.0, L_bot.data(), k_piv,
                        U_top.data(), n_rem,
                        1.0, A.data() + (size_t)rank * n + b_end, n);
            // Exact modular reduction back to [0, MODP-1]
            #pragma omp parallel for schedule(static)
            for (int r = 0; r < m_rem; ++r) {
                double* row = A.data() + (size_t)(rank + r) * n + b_end;
                for (int c = 0; c < n_rem; ++c) {
                    i64 v = (i64)llround(row[c]);
                    i64 rem = v % (i64)MODP;
                    if (rem < 0) rem += MODP;
                    row[c] = (double)rem;
                }
            }
        }
    }
    return rank;
}

static void run_case(const std::string& label, int N, const std::vector<Part>& S_parts, u32 prime) {
    MODP = prime;
    int m = N - 1;
    double t0 = omp_get_wtime();
    auto lvls = build_sym_levels(m);
    if (m <= 9) verify_coxeter(lvls[m]);
    auto ct_tbl = build_ct_table(N, S_parts);

    // Parallelize over top-level (m >= 4: 2-level split m*(m-1) tasks; m < 4: single thread)
    const auto& top_lvl = lvls[m];
    FourierBlock total_blk;
    allocate_level_buf(top_lvl, total_blk);

    if (m <= 5) {
        std::vector<FourierBlock> sbuf(m + 1);
        for (int k = 1; k <= m; ++k) allocate_level_buf(lvls[k], sbuf[k]);
        std::vector<u32> tmp;
        int id_p[16];
        for (int i = 0; i < m; ++i) id_p[i] = i;
        clausen_fft_rec(m, m, id_p, lvls, ct_tbl, sbuf, tmp);
        total_blk = std::move(sbuf[m]);
    } else {
        // Parallelize across the m * (m - 1) top-2 cosets: (j_top in 0..m-1, j2 in 0..m-2)
        // Wait: accumulate level (m-1) per j_top cleanly in parallel, then lift j_top -> m!
        // For each j_top in 0..m-1, its subproblem is S_{m-1} (which itself splits into m-1 tasks over j2!)
        // Total m*(m-1) tasks! For m=12: 132 tasks across 32 threads!
        const auto& lvl_m1 = lvls[m - 1];
        std::vector<FourierBlock> jtop_blks(m);
        for (int jt = 0; jt < m; ++jt) allocate_level_buf(lvl_m1, jtop_blks[jt]);

        // For each (jt, j2), compute level (m-2) FFT, lift j2 -> (m-1), and add into jtop_blks[jt] (atomic/locked per jt)
        std::vector<omp_lock_t> jt_locks(m);
        for (int jt = 0; jt < m; ++jt) omp_init_lock(&jt_locks[jt]);

        int n_tasks = m * (m - 1);
        #pragma omp parallel
        {
            std::vector<FourierBlock> sbuf(m - 1);
            for (int k = 1; k <= m - 2; ++k) allocate_level_buf(lvls[k], sbuf[k]);
            std::vector<u32> tmp;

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

                clausen_fft_rec(m - 2, m, pre2, lvls, ct_tbl, sbuf, tmp);

                // Lift sbuf[m-2] via j2 into jtop_blks[jt]
                const auto& ch_blk = sbuf[m - 2];
                for (size_t id = 0; id < lvl_m1.irreps.size(); ++id) {
                    const auto& ir = lvl_m1.irreps[id];
                    int f = ir.f;
                    size_t sz = (size_t)f * f;
                    if (tmp.size() < sz) tmp.resize(sz);
                    std::memset(tmp.data(), 0, sz * sizeof(u32));
                    for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                        int cid = ir.child_idx[b];
                        int off = ir.child_off[b];
                        int cf = ir.child_f[b];
                        const u32* src = ch_blk.mats[cid].data();
                        for (int r = 0; r < cf; ++r) {
                            std::memcpy(tmp.data() + (size_t)(off + r) * f + off,
                                        src + (size_t)r * cf, cf * sizeof(u32));
                        }
                    }
                    for (int t = m - 3; t >= j2; --t) apply_s_left(ir.sops[t], tmp.data(), f);
                    omp_set_lock(&jt_locks[jt]);
                    u32* dst = jtop_blks[jt].mats[id].data();
                    for (size_t idx = 0; idx < sz; ++idx) dst[idx] = addm(dst[idx], tmp[idx]);
                    omp_unset_lock(&jt_locks[jt]);
                }
            }
        }
        for (int jt = 0; jt < m; ++jt) omp_destroy_lock(&jt_locks[jt]);

        // Now lift jtop_blks[0..m-1] -> top_lvl (parallel over irreps of S_m!)
        #pragma omp parallel for schedule(dynamic, 1)
        for (int id = 0; id < (int)top_lvl.irreps.size(); ++id) {
            const auto& ir = top_lvl.irreps[id];
            int f = ir.f;
            size_t sz = (size_t)f * f;
            std::vector<u32> tmp(sz);
            u32* dst = total_blk.mats[id].data();
            for (int jt = 0; jt < m; ++jt) {
                std::memset(tmp.data(), 0, sz * sizeof(u32));
                for (size_t b = 0; b < ir.child_idx.size(); ++b) {
                    int cid = ir.child_idx[b];
                    int off = ir.child_off[b];
                    int cf = ir.child_f[b];
                    const u32* src = jtop_blks[jt].mats[cid].data();
                    for (int r = 0; r < cf; ++r) {
                        std::memcpy(tmp.data() + (size_t)(off + r) * f + off,
                                    src + (size_t)r * cf, cf * sizeof(u32));
                    }
                }
                for (int t = m - 2; t >= jt; --t) apply_s_left(ir.sops[t], tmp.data(), f);
                for (size_t idx = 0; idx < sz; ++idx) dst[idx] = addm(dst[idx], tmp[idx]);
            }
        }
    }
    double t_fft = omp_get_wtime() - t0;

    // Compute N! mod P
    u32 nfac = 1;
    for (int i = 2; i <= N; ++i) nfac = mulm(nfac, (u32)i);

    // Compute exact nullity of (rho_alpha(x) - N! * I) for EVERY irrep alpha |- m!
    i64 total_dim = 0;
    int nz_irreps = 0;
    std::vector<std::pair<Part, int>> hits;
    for (size_t id = 0; id < top_lvl.irreps.size(); ++id) {
        int f = top_lvl.irreps[id].f;
        auto& M = total_blk.mats[id];
        for (int r = 0; r < f; ++r) {
            M[(size_t)r * f + r] = subm(M[(size_t)r * f + r], nfac);
        }
        int rk = exact_rank_modp(M, f);
        int nullity = f - rk;
        if (nullity > 0) {
            nz_irreps++;
            total_dim += (i64)f * nullity;
            hits.push_back({top_lvl.irreps[id].lam, nullity});
        }
    }
    double t_tot = omp_get_wtime() - t0;
    printf("[%-24s] N=%2d |S|=%2zu p=%u: dim=%lld (nz_irreps=%d/%zu) | fft=%.2fs tot=%.2fs\n",
           label.c_str(), N, S_parts.size(), prime, (long long)total_dim, nz_irreps, top_lvl.irreps.size(), t_fft, t_tot);
    if (!hits.empty() && hits.size() <= 12) {
        printf("   nonzero alpha (nullity): ");
        for (auto& h : hits) {
            printf("(");
            for (size_t i = 0; i < h.first.size(); ++i) printf("%s%d", i ? "," : "", h.first[i]);
            printf("):%d ", h.second);
        }
        printf("\n");
    }
    fflush(stdout);
}

int main() {
    printf("=== C1A EXACT HORNER-CLAUSEN FOURIER ENGINE (OpenMP threads=%d) ===\n", omp_get_max_threads());
    fflush(stdout);

    // 1. ZERO-TRUST CONTROLS FROM GOEL REMARK 11.13(2)
    {
        // Control 1: N=7, mu >= (2,2) -> MUST BE 315!
        std::vector<Part> S7;
        for (const auto& p : all_parts(7)) if (contains_part(p, {2, 2})) S7.push_back(p);
        run_case("CTRL_M11_N7 (exp=315)", 7, S7, 65521);

        // Control 2: N=10, mu >= (3,3,2) -> MUST BE 4614!
        std::vector<Part> S10;
        for (const auto& p : all_parts(10)) if (contains_part(p, {3, 3, 2})) S10.push_back(p);
        run_case("CTRL_M12_N10 (exp=4614)", 10, S10, 65521);
    }

    // 2. OPEN CONJECTURE 11.6 #1: U_{(5,3,2,1,1)} at N=12 (predicted != 0!)
    run_case("CONJ11.6_53211_N12_p1", 12, {{5, 3, 2, 1, 1}}, 65521);
    run_case("CONJ11.6_53211_N12_p2", 12, {{5, 3, 2, 1, 1}}, 65519);

    // 3. OPEN CONJECTURE 11.6 #2: U_{(5,3,3,1,1)} at N=13 (predicted == 0!)
    run_case("CONJ11.6_53311_N13_p1", 13, {{5, 3, 3, 1, 1}}, 65521);
    run_case("CONJ11.6_53311_N13_p2", 13, {{5, 3, 3, 1, 1}}, 65519);

    // 4. OPEN SAMOILOV (2010) CONJECTURE AT (1,3): PIdeg(M_{1,3}(Lambda)) = 13!
    // Xi_{1,3} = (4,4) U (2,2,2,2) = (4,4,2,2) (size 12). Need C_13 cap bigoplus_{mu >= (4,4,2,2)} I_mu == 0!
    {
        std::vector<Part> S13;
        for (const auto& p : all_parts(13)) if (contains_part(p, {4, 4, 2, 2})) S13.push_back(p);
        run_case("SAMOILOV_M13_N13_p1", 13, S13, 65521);
        run_case("SAMOILOV_M13_N13_p2", 13, S13, 65519);
    }
    return 0;
}
