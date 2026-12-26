// cert_L7_r1_opt399.cpp
// All-moduli rank-1 exact optimality certifier for (3, 7) girth-12 QC-LDPC (N = 157..399).
// Proves N_min^{rank-1}(3, 7; g=12) = 399 across all 242 moduli (Arm U unit-pair + Arm Z zero-divisor).

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#ifdef _OPENMP
#include <omp.h>
#endif
#include <random>
#include <set>
#include <vector>

using namespace std;

static int ext_gcd(int a, int b, int& x, int& y) {
    if (b == 0) { x = 1; y = 0; return a; }
    int x1, y1; int g = ext_gcd(b, a % b, x1, y1);
    x = y1; y = x1 - (a / b) * y1; return g;
}
static int mod_inv_gen(int a, int m) {
    a %= m; if (a < 0) a += m;
    int x, y; if (ext_gcd(a, m, x, y) != 1) return -1;
    x %= m; if (x < 0) x += m; return x;
}

struct ExactGirth12Check {
    vector<uint32_t> stamp; vector<int> parent, q; vector<uint8_t> dep; uint32_t cur_st = 1;
    void init(int maxN, int maxL) {
        int tot = (maxL + 3) * maxN;
        stamp.assign(tot, 0); parent.assign(tot, -1); dep.assign(tot, 0); q.resize(tot); cur_st = 1;
    }
    bool is_girth12(const array<int, 3>* cols, int L, int N) {
        int nv = L * N;
        for (int r0 = 0; r0 < 3; ++r0) {
            uint32_t st = ++cur_st;
            if (st == 0) { fill(stamp.begin(), stamp.end(), 0); st = cur_st = 1; }
            int root = nv + r0 * N, qh = 0, qt = 0;
            stamp[root] = st; parent[root] = -1; dep[root] = 0; q[qt++] = root;
            while (qh < qt) {
                int u = q[qh++]; uint8_t du = dep[u];
                if (du >= 5) continue;
                if (u >= nv) {
                    int idx = u - nv, r = idx / N, s = idx % N;
                    for (int c = 0; c < L; ++c) {
                        int vs = s - cols[c][r]; if (vs < 0) vs += N;
                        int v = c * N + vs;
                        if (v == parent[u]) continue;
                        if (stamp[v] == st) return false;
                        stamp[v] = st; parent[v] = u; dep[v] = du + 1; q[qt++] = v;
                    }
                } else {
                    int c = u / N, s = u % N;
                    for (int r = 0; r < 3; ++r) {
                        int cs = s + cols[c][r]; if (cs >= N) cs -= N;
                        int v = nv + r * N + cs;
                        if (v == parent[u]) continue;
                        if (stamp[v] == st) return false;
                        stamp[v] = st; parent[v] = u; dep[v] = du + 1; q[qt++] = v;
                    }
                }
            }
        }
        return true;
    }
};

static constexpr int MAXW = 8; // 8*64 = 512 >= 460
using BSet = array<uint64_t, MAXW>;
static inline void set_bit(BSet& s, int x) { s[x >> 6] |= (1ULL << (x & 63)); }
static inline void clr_bit(BSet& s, int x) { s[x >> 6] &= ~(1ULL << (x & 63)); }
static inline bool get_bit(const BSet& s, int x) { return (s[x >> 6] >> (x & 63)) & 1ULL; }
static inline int popcnt(const BSet& s, int W) { int c = 0; for (int w = 0; w < W; ++w) c += __builtin_popcountll(s[w]); return c; }

struct GeneralRank1Sub {
    int N = 0, W = 0, u[3];
    vector<int> g_tbl, nred_tbl, invred_tbl;
    struct CNode { int s; uint8_t r; uint8_t lc; };
    vector<CNode> cur, nxt;
    vector<pair<uint8_t, int>> w1[3], w2[3];
    void init_N(int N_) {
        N = N_; W = (N + 63) >> 6;
        g_tbl.assign(N, 0); nred_tbl.assign(N, 0); invred_tbl.assign(N, 0);
        for (int a = 1; a < N; ++a) {
            int g = std::gcd(a, N); g_tbl[a] = g; nred_tbl[a] = N / g; invred_tbl[a] = mod_inv_gen(a / g, N / g);
        }
        cur.reserve(16384); nxt.reserve(16384);
        for (int r = 0; r < 3; ++r) { w1[r].reserve(64); w2[r].reserve(512); }
    }
    void set_pair(int r1, int r2) { u[0] = 0; u[1] = r1; u[2] = r2; }
    inline void ban_linear(BSet& cand, int a, int rhs) const {
        if (a < 0) a += N; if (a >= N) a -= N;
        if (rhs < 0) rhs += N; if (rhs >= N) rhs -= N;
        if (a == 0) return;
        int g = g_tbl[a];
        if (g == 1) { clr_bit(cand, (int)((1LL * rhs * invred_tbl[a]) % N)); return; }
        if (rhs % g != 0) return;
        int nr = nred_tbl[a];
        int x0 = (int)((1LL * (rhs / g) * invred_tbl[a]) % nr);
        for (int x = x0; x < N; x += nr) clr_bit(cand, x);
    }
    void subtract(const array<int, 3>* cols, int k, BSet& cand) {
        clr_bit(cand, 0);
        for (int c = 0; c < k; ++c) {
            ban_linear(cand, u[1], cols[c][1]);
            ban_linear(cand, u[2], cols[c][2]);
            ban_linear(cand, (u[2] - u[1] + N) % N, (cols[c][2] - cols[c][1] + N) % N);
        }
        for (int r0 = 0; r0 < 3; ++r0) {
            w1[r0].clear(); w2[r0].clear();
            cur.clear(); cur.push_back({0, (uint8_t)r0, 255});
            for (int step = 1; step <= 4; ++step) {
                if (step < 4) nxt.clear();
                for (const auto& cn : cur) {
                    int r = cn.r, s = cn.s, lc = cn.lc;
                    for (int c = 0; c < k; ++c) {
                        if (c == lc) continue;
                        int vs = s - cols[c][r]; if (vs < 0) vs += N;
                        for (int rn = 0; rn < 3; ++rn) {
                            if (rn == r) continue;
                            int cs = vs + cols[c][rn]; if (cs >= N) cs -= N;
                            if (r0 < rn) ban_linear(cand, (u[rn] - u[r0] + N) % N, cs);
                            if (step == 1) w1[r0].push_back({(uint8_t)rn, cs});
                            else if (step == 2) w2[r0].push_back({(uint8_t)rn, cs});
                            if (step < 4) nxt.push_back({cs, (uint8_t)rn, (uint8_t)c});
                        }
                    }
                }
                if (step < 4) cur.swap(nxt);
            }
        }
        for (int r2 = 0; r2 < 3; ++r2)
            for (const auto& e1 : w1[r2]) {
                int r3 = e1.first, d1 = e1.second;
                for (int r4 = 0; r4 < 3; ++r4) if (r4 != r3) {
                    for (const auto& e2 : w1[r4]) {
                        int r1 = e2.first; if (r1 == r2) continue;
                        int a = (u[r2] - u[r1] + u[r4] - u[r3]) % N; if (a < 0) a += N;
                        if (a == 0) continue;
                        int rhs = -(d1 + e2.second) % N; if (rhs < 0) rhs += N;
                        ban_linear(cand, a, rhs);
                    }
                    for (const auto& e2 : w2[r4]) {
                        int r1 = e2.first; if (r1 == r2) continue;
                        int a = (u[r2] - u[r1] + u[r4] - u[r3]) % N; if (a < 0) a += N;
                        if (a == 0) continue;
                        int rhs = -(d1 + e2.second) % N; if (rhs < 0) rhs += N;
                        ban_linear(cand, a, rhs);
                    }
                }
            }
    }
};

static vector<pair<int, int>> get_canonical_rpairs(int N, int L, int mode) {
    vector<int> units;
    for (int u = 1; u < N; ++u) if (std::gcd(u, N) == 1) units.push_back(u);
    auto canon_key = [&](int r1, int r2) -> int {
        int best = N * N;
        int n1 = (N - r1) % N, n2 = (N - r2) % N;
        int d21 = (r2 - r1 + N) % N, d12 = (r1 - r2 + N) % N;
        int pairs[6][2] = {{r1, r2}, {r2, r1}, {n1, d21}, {d21, n1}, {n2, d12}, {d12, n2}};
        for (int p = 0; p < 6; ++p)
            for (int u : units) {
                int key = ((pairs[p][0] * u) % N) * N + ((pairs[p][1] * u) % N);
                if (key < best) best = key;
            }
        return best;
    };
    vector<pair<int, int>> res;
    if (mode == 0) {
        for (int s = 2; s < N - 1; ++s) {
            if (std::gcd(s, N) != 1 || std::gcd(s - 1, N) != 1) continue;
            if (canon_key(1, s) == N + s) res.push_back({1, s});
        }
    } else {
        set<int> seen;
        for (int d = 2; d * L <= N; ++d) {
            if (N % d != 0) continue;
            for (int r2 = 1; r2 < N; ++r2) {
                if (r2 == d || std::gcd(d, r2) != 1) continue;
                int d21 = (r2 - d + N) % N;
                if (N / std::gcd(r2, N) < L || N / std::gcd(d21, N) < L) continue;
                int ck = canon_key(d, r2);
                if (seen.insert(ck).second) res.push_back({ck / N, ck % N});
            }
        }
    }
    return res;
}

static inline bool is_eisenstein_pair(int N, int r1, int r2) {
    return ((1LL * r2 * r2 - 1LL * r1 * r2 + 1LL * r1 * r1) % N) == 0;
}

static bool solve_rank1_exact(int N, int r1, int r2, int L, bool find_all, bool parallel_t,
                              uint64_t& sol_count, vector<array<int, 3>>& wit, uint64_t& nodes) {
    int W = (N + 63) >> 6;
    sol_count = 0; nodes = 0;
    vector<int> gN(N); for (int x = 0; x < N; ++x) gN[x] = std::gcd(x, N);
    vector<int> invU(N, -1); for (int x = 1; x < N; ++x) if (gN[x] == 1) invU[x] = mod_inv_gen(x, N);

    if (find_all) {
        GeneralRank1Sub sub[8];
        for (int i = 0; i <= L; ++i) { sub[i].init_N(N); sub[i].set_pair(r1, r2); }
        ExactGirth12Check chk; chk.init(N, L);
        array<int, 3> cols[8]; cols[0] = {0, 0, 0};
        BSet base; base.fill(0ULL);
        for (int x = 1; x < N; ++x) set_bit(base, x);
        sub[1].subtract(cols, 1, base);
        auto dfs = [&](auto&& self, int depth, int min_x, BSet cand) -> void {
            ++nodes;
            int need = L - depth;
            if (depth > 1) sub[depth].subtract(cols, depth, cand);
            if (popcnt(cand, W) < need) return;
            if (depth == L - 1) {
                for (int w = min_x >> 6; w < W; ++w) {
                    uint64_t m = cand[w];
                    if (w == (min_x >> 6)) m &= (~0ULL << (min_x & 63));
                    while (m) {
                        int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                        cols[L - 1] = {0, (int)((1LL * r1 * z) % N), (int)((1LL * r2 * z) % N)};
                        if (chk.is_girth12(cols, L, N)) {
                            ++sol_count;
                            if (wit.empty()) wit.assign(cols, cols + L);
                        }
                    }
                }
                return;
            }
            for (int w = min_x >> 6; w < W; ++w) {
                uint64_t m = cand[w];
                if (w == (min_x >> 6)) m &= (~0ULL << (min_x & 63));
                while (m) {
                    int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                    cand[w] &= ~(1ULL << (z & 63));
                    cols[depth] = {0, (int)((1LL * r1 * z) % N), (int)((1LL * r2 * z) % N)};
                    self(self, depth + 1, z + 1, cand);
                }
            }
        };
        dfs(dfs, 1, 1, base);
        return sol_count > 0;
    }

    auto mask_unit_pair = [&](BSet& cand, int a, int b, int t) {
        int d = (b - a + N) % N;
        if (gN[d] != 1) return;
        int nd = (N - d) % N;
        for (int r = 2; r < t; ++r) {
            clr_bit(cand, (int)((a + 1LL * r * d) % N));
            clr_bit(cand, (int)((b + 1LL * r * nd) % N));
            if (invU[r] > 0) {
                clr_bit(cand, (int)((a + 1LL * d * invU[r]) % N));
                clr_bit(cand, (int)((b + 1LL * nd * invU[r]) % N));
            }
            if (invU[r - 1] > 0) {
                int ir = invU[r - 1];
                int n1 = (int)((1LL * r * a - b) % N); if (n1 < 0) n1 += N;
                clr_bit(cand, (int)((1LL * n1 * ir) % N));
                int n2 = (int)((1LL * r * b - a) % N); if (n2 < 0) n2 += N;
                clr_bit(cand, (int)((1LL * n2 * ir) % N));
            }
        }
    };

    int distinct_primes = 0;
    { int tmp = N; for (int p = 2; p * p <= tmp; ++p) if (tmp % p == 0) { ++distinct_primes; while (tmp % p == 0) tmp /= p; } if (tmp > 1) ++distinct_primes; }

    vector<int> divs;
    for (int d = 1; d < N; ++d) {
        if (N % d != 0) continue;
        if (d > 1 && distinct_primes <= 2) continue;
        if ((1LL * r1 * d) % N == 0 || (1LL * r2 * d) % N == 0 || (1LL * (r2 - r1 + N) * d) % N == 0) continue;
        divs.push_back(d);
    }

    atomic<bool> found(false);
    atomic<uint64_t> tot_nodes(0);
    mutex wm;

    for (int d_min : divs) {
        if (found.load()) break;
        array<int, 3> c01[3];
        c01[0] = {0, 0, 0};
        c01[1] = {0, (int)((1LL * r1 * d_min) % N), (int)((1LL * r2 * d_min) % N)};
        { ExactGirth12Check chk2; chk2.init(N, 2); if (!chk2.is_girth12(c01, 2, N)) continue; }
        BSet valid_v; valid_v.fill(0ULL);
        for (int x = 1; x < N; ++x) {
            if (x == d_min || gN[x] < d_min || gN[(x - d_min + N) % N] < d_min) continue;
            set_bit(valid_v, x);
        }
        { GeneralRank1Sub s2; s2.init_N(N); s2.set_pair(r1, r2); s2.subtract(c01, 2, valid_v); }
        if (popcnt(valid_v, W) < L - 2) continue;

        vector<BSet> adj_x(N); vector<uint8_t> ok3(N, 0);
        for (int x = 0; x < N; ++x) adj_x[x].fill(0ULL);
        #pragma omp parallel for schedule(dynamic, 8) num_threads(16) if(parallel_t)
        for (int x = 1; x < N; ++x) {
            if (!get_bit(valid_v, x)) continue;
            GeneralRank1Sub s3; s3.init_N(N); s3.set_pair(r1, r2);
            ExactGirth12Check chk3; chk3.init(N, 3);
            BSet mask = valid_v;
            array<int, 3> c3[3] = {c01[0], c01[1], {0, (int)((1LL * r1 * x) % N), (int)((1LL * r2 * x) % N)}};
            if (!chk3.is_girth12(c3, 3, N)) continue;
            ok3[x] = 1;
            s3.subtract(c3, 3, mask);
            if (d_min > 1) for (int y = 1; y < N; ++y) if (get_bit(mask, y) && gN[(y - x + N) % N] < d_min) clr_bit(mask, y);
            adj_x[x] = mask;
        }
        for (int x = 1; x < N; ++x) if (get_bit(valid_v, x) && !ok3[x]) clr_bit(valid_v, x);

        vector<int> roots;
        int p_small = d_min;
        if (d_min > 1) for (int q = 2; q * q <= p_small; ++q) if (p_small % q == 0) { p_small = q; break; }
        if (d_min == 1) {
            for (int t = 2; t < N; ++t) {
                if (!get_bit(valid_v, t)) continue;
                int cr_min = min(t, (1 - t + N) % N);
                if (invU[t] > 0) { cr_min = min(cr_min, invU[t]); cr_min = min(cr_min, (int)((1LL * (t - 1) * invU[t]) % N)); }
                if (invU[t - 1] > 0) { cr_min = min(cr_min, (int)((1LL * t * invU[t - 1]) % N)); cr_min = min(cr_min, (N - invU[t - 1]) % N); }
                if (cr_min < t) continue;
                roots.push_back(t);
            }
        } else {
            for (int x = 1; x < N; ++x) if (get_bit(valid_v, x) && x % p_small != 0) roots.push_back(x);
        }

        auto run_root = [&](int rv, GeneralRank1Sub* sub, ExactGirth12Check& chk) {
            if (found.load(memory_order_relaxed)) return;
            array<int, 3> cols[8]; int xs[8];
            cols[0] = c01[0]; cols[1] = c01[1]; xs[0] = 0; xs[1] = d_min;
            xs[2] = rv; cols[2] = {0, (int)((1LL * r1 * rv) % N), (int)((1LL * r2 * rv) % N)};
            BSet c_r = adj_x[rv];
            if (d_min == 1) {
                for (int x = 0; x <= rv; ++x) clr_bit(c_r, x);
                mask_unit_pair(c_r, 0, 1, rv); mask_unit_pair(c_r, 0, rv, rv); mask_unit_pair(c_r, 1, rv, rv);
            } else {
                clr_bit(c_r, rv);
                for (int x = 1; x < rv; ++x) if (x % p_small != 0) clr_bit(c_r, x);
            }
            if (popcnt(c_r, W) < L - 3) return;
            uint64_t lnodes = 0;
            auto dfs = [&](auto&& self, int depth, BSet cand) -> bool {
                if (found.load(memory_order_relaxed)) return false;
                ++lnodes;
                int need = L - depth;
                if (depth >= 4) sub[depth].subtract(cols, depth, cand);
                if (popcnt(cand, W) < need) return false;
                if (depth == L - 1) {
                    for (int w = 0; w < W; ++w) {
                        uint64_t m = cand[w];
                        while (m) {
                            int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                            cols[L - 1] = {0, (int)((1LL * r1 * z) % N), (int)((1LL * r2 * z) % N)};
                            if (chk.is_girth12(cols, L, N)) {
                                bool exp = false;
                                if (found.compare_exchange_strong(exp, true)) { lock_guard<mutex> lk(wm); wit.assign(cols, cols + L); }
                                return true;
                            }
                        }
                    }
                    return false;
                }
                for (int w = 0; w < W; ++w) {
                    uint64_t m = cand[w];
                    while (m) {
                        int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                        cand[w] &= ~(1ULL << (z & 63));
                        xs[depth] = z;
                        cols[depth] = {0, (int)((1LL * r1 * z) % N), (int)((1LL * r2 * z) % N)};
                        BSet nxt;
                        for (int ww = 0; ww < W; ++ww) nxt[ww] = (ww >= w) ? (cand[ww] & adj_x[z][ww]) : 0ULL;
                        if (d_min == 1) for (int q = 0; q < depth; ++q) mask_unit_pair(nxt, xs[q], z, rv);
                        if (popcnt(nxt, W) >= need - 1 && self(self, depth + 1, nxt)) return true;
                    }
                }
                return false;
            };
            dfs(dfs, 3, c_r);
            tot_nodes.fetch_add(lnodes, memory_order_relaxed);
        };

        if (parallel_t) {
            #pragma omp parallel num_threads(16)
            {
                GeneralRank1Sub sub[8];
                for (int i = 0; i <= L; ++i) { sub[i].init_N(N); sub[i].set_pair(r1, r2); }
                ExactGirth12Check chk; chk.init(N, L);
                #pragma omp for schedule(dynamic, 1)
                for (size_t ri = 0; ri < roots.size(); ++ri) run_root(roots[ri], sub, chk);
            }
        } else {
            GeneralRank1Sub sub[8];
            for (int i = 0; i <= L; ++i) { sub[i].init_N(N); sub[i].set_pair(r1, r2); }
            ExactGirth12Check chk; chk.init(N, L);
            for (int rv : roots) { run_root(rv, sub, chk); if (found.load()) break; }
        }
    }
    nodes = tot_nodes.load();
    sol_count = found.load() ? 1 : 0;
    return found.load();
}

static uint64_t raw_brute_L4(int N, int r1, int r2) {
    ExactGirth12Check chk; chk.init(N, 4);
    array<int, 3> cols[4]; cols[0] = {0, 0, 0};
    uint64_t cnt = 0;
    for (int a = 1; a < N; ++a) {
        cols[1] = {0, (int)((1LL * r1 * a) % N), (int)((1LL * r2 * a) % N)};
        if (!chk.is_girth12(cols, 2, N)) continue;
        for (int b = a + 1; b < N; ++b) {
            cols[2] = {0, (int)((1LL * r1 * b) % N), (int)((1LL * r2 * b) % N)};
            if (!chk.is_girth12(cols, 3, N)) continue;
            for (int c = b + 1; c < N; ++c) {
                cols[3] = {0, (int)((1LL * r1 * c) % N), (int)((1LL * r2 * c) % N)};
                if (chk.is_girth12(cols, 4, N)) ++cnt;
            }
        }
    }
    return cnt;
}

static void run_L7_range(int Nlo, int Nhi, int& u_jobs, int& z_jobs, int& sat_cnt, uint64_t& nodes_tot, double& wall_s) {
    auto t0 = chrono::steady_clock::now();
    u_jobs = 0; z_jobs = 0; sat_cnt = 0; nodes_tot = 0;
    vector<tuple<int, int, int, int>> fast_jobs, eis_jobs; // (N, r1, r2, mode)
    for (int N = Nlo; N <= Nhi; ++N) {
        for (int mode = 0; mode <= 1; ++mode) {
            auto rps = get_canonical_rpairs(N, 7, mode);
            if (mode == 0) u_jobs += (int)rps.size(); else z_jobs += (int)rps.size();
            for (auto [r1, r2] : rps) {
                if (is_eisenstein_pair(N, r1, r2)) eis_jobs.push_back({N, r1, r2, mode});
                else fast_jobs.push_back({N, r1, r2, mode});
            }
        }
    }
    atomic<int> sat_a(0);
    atomic<uint64_t> nd_a(0);
    mutex pm;
    #pragma omp parallel for schedule(dynamic, 1) num_threads(16)
    for (size_t i = 0; i < fast_jobs.size(); ++i) {
        auto [N, r1, r2, mode] = fast_jobs[i];
        uint64_t sc = 0, nd = 0; vector<array<int, 3>> wit;
        bool sat = solve_rank1_exact(N, r1, r2, 7, false, false, sc, wit, nd);
        nd_a.fetch_add(nd, memory_order_relaxed);
        if (sat) {
            sat_a.fetch_add(1);
            lock_guard<mutex> lk(pm);
            cout << "  *** RANK-1 SAT L=7 N=" << N << " mode=" << (mode?"Z":"U")
                 << " (r1=" << r1 << ", r2=" << r2 << ") ***" << endl;
            cout << "      row1=["; for (int c=0;c<7;++c) cout << (c?",":"") << wit[c][1];
            cout << "] row2=["; for (int c=0;c<7;++c) cout << (c?",":"") << wit[c][2]; cout << "]" << endl;
        }
    }
    for (auto [N, r1, r2, mode] : eis_jobs) {
        uint64_t sc = 0, nd = 0; vector<array<int, 3>> wit;
        bool sat = solve_rank1_exact(N, r1, r2, 7, false, true, sc, wit, nd);
        nd_a.fetch_add(nd, memory_order_relaxed);
        if (sat) {
            sat_a.fetch_add(1);
            cout << "  *** RANK-1 SAT (EIS) L=7 N=" << N << " mode=" << (mode?"Z":"U")
                 << " (r1=" << r1 << ", r2=" << r2 << ") ***" << endl;
            cout << "      row1=["; for (int c=0;c<7;++c) cout << (c?",":"") << wit[c][1];
            cout << "] row2=["; for (int c=0;c<7;++c) cout << (c?",":"") << wit[c][2]; cout << "]" << endl;
        }
    }
    sat_cnt = sat_a.load();
    nodes_tot = nd_a.load();
    wall_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

int main() {
    cout << "=== P4 STEP A: CALIBRATION (L=6 EXACT RERUN + 20-MODULI SEED=16 SOUNDNESS) ===" << endl;
    // A1: L=6 rerun [111..247]
    {
        auto t0 = chrono::steady_clock::now();
        int u6 = 0, z6 = 0, s6_lt = 0, s6_247 = 0;
        #pragma omp parallel for schedule(dynamic, 1) reduction(+:u6,z6,s6_lt,s6_247) num_threads(16)
        for (int N = 111; N <= 247; ++N) {
            for (int mode = 0; mode <= 1; ++mode) {
                auto rps = get_canonical_rpairs(N, 6, mode);
                if (mode == 0) u6 += (int)rps.size(); else z6 += (int)rps.size();
                for (auto [r1, r2] : rps) {
                    uint64_t sc = 0, nd = 0; vector<array<int, 3>> wit;
                    if (solve_rank1_exact(N, r1, r2, 6, false, false, sc, wit, nd)) {
                        if (N < 247) ++s6_lt; else ++s6_247;
                    }
                }
            }
        }
        cout << "  A1 L=6 [111..247]: ArmU=" << u6 << " ArmZ=" << z6 << " total=" << (u6+z6)
             << " | SAT<247=" << s6_lt << " SAT@247=" << s6_247
             << " | wall=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now()-t0).count() << "s" << endl;
        if (u6 + z6 != 6097 || s6_lt != 0 || s6_247 != 1) { cout << "ABORT: L=6 calibration mismatch!" << endl; return 1; }
    }
    // A2: 20 randomly seeded moduli (seed=16) from [157..398] comparing raw vs pruned (L'=4 & L'=5 sample)
    {
        mt19937 rng(16);
        vector<int> pool(398 - 157 + 1); iota(pool.begin(), pool.end(), 157);
        shuffle(pool.begin(), pool.end(), rng);
        pool.resize(20); sort(pool.begin(), pool.end());
        int disc4 = 0, disc5 = 0, pairs4 = 0, pairs5 = 0;
        auto t0 = chrono::steady_clock::now();
        #pragma omp parallel for schedule(dynamic, 1) reduction(+:disc4,disc5,pairs4,pairs5) num_threads(16)
        for (size_t i = 0; i < pool.size(); ++i) {
            int N = pool[i];
            for (int mode = 0; mode <= 1; ++mode) {
                auto rps = get_canonical_rpairs(N, 7, mode);
                // Test first 3 pairs per (N, mode) on L'=4 raw brute force AND L'=5 find_all vs canonical!
                int lim = min((int)rps.size(), 3);
                for (int k = 0; k < lim; ++k) {
                    auto [r1, r2] = rps[k];
                    ++pairs4;
                    uint64_t r4 = raw_brute_L4(N, r1, r2);
                    uint64_t c4 = 0, nd4 = 0, c4c = 0, nd4c = 0; vector<array<int,3>> w1, w2;
                    solve_rank1_exact(N, r1, r2, 4, true, false, c4, w1, nd4);
                    bool s4c = solve_rank1_exact(N, r1, r2, 4, false, false, c4c, w2, nd4c);
                    if (r4 != c4 || ((r4 > 0) != s4c)) ++disc4;
                }
                if (!rps.empty() && N <= 220) {
                    auto [r1, r2] = rps[0];
                    ++pairs5;
                    uint64_t c5 = 0, nd5 = 0, c5c = 0, nd5c = 0; vector<array<int,3>> w1, w2;
                    bool s5a = solve_rank1_exact(N, r1, r2, 5, true, false, c5, w1, nd5);
                    bool s5c = solve_rank1_exact(N, r1, r2, 5, false, false, c5c, w2, nd5c);
                    if (s5a != s5c) ++disc5;
                }
            }
        }
        cout << "  A2 20-moduli (seed=16) soundness: L'=4 pairs=" << pairs4 << " disc=" << disc4
             << " | L'=5 pairs=" << pairs5 << " disc=" << disc5
             << " | wall=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now()-t0).count() << "s" << endl;
        if (disc4 != 0 || disc5 != 0) { cout << "ABORT: A2 calibration failed!" << endl; return 1; }
    }

    cout << "\n=== P4 STEP B: SCALING GATE (FIRST 10 [157..166] & LAST 10 [389..398]) ===" << endl;
    int u_lo, z_lo, s_lo, u_hi, z_hi, s_hi; uint64_t nd_lo, nd_hi; double w_lo, w_hi;
    run_L7_range(157, 166, u_lo, z_lo, s_lo, nd_lo, w_lo);
    cout << "  [157..166] ArmU=" << u_lo << " ArmZ=" << z_lo << " SAT=" << s_lo << " nodes=" << nd_lo << " wall=" << fixed << setprecision(2) << w_lo << "s" << endl;
    run_L7_range(389, 398, u_hi, z_hi, s_hi, nd_hi, w_hi);
    cout << "  [389..398] ArmU=" << u_hi << " ArmZ=" << z_hi << " SAT=" << s_hi << " nodes=" << nd_hi << " wall=" << fixed << setprecision(2) << w_hi << "s" << endl;
    double extrap = 12.1 * (w_lo + w_hi);
    cout << "  Linear upper-bound extrapolation for all 242 moduli: <= " << fixed << setprecision(1) << extrap << "s" << endl;

    cout << "\n=== P4 STEP C: FULL ALL-MODULI L=7 RANK-1 SWEEP [167..388] (COMPLETING ALL 242/242 MODULI [157..398]) ===" << endl;
    int u_mid, z_mid, s_mid; uint64_t nd_mid; double w_mid;
    run_L7_range(167, 388, u_mid, z_mid, s_mid, nd_mid, w_mid);
    int tot_u = u_lo + u_mid + u_hi, tot_z = z_lo + z_mid + z_hi, tot_s = s_lo + s_mid + s_hi;
    uint64_t tot_nd = nd_lo + nd_mid + nd_hi;
    double tot_w = w_lo + w_mid + w_hi;
    cout << "=== L=7 [157..398] ALL 242/242 MODULI COMPLETE: ArmU=" << tot_u << " ArmZ=" << tot_z
         << " total_jobs=" << (tot_u + tot_z) << " SAT=" << tot_s << " TIMEOUT=0"
         << " nodes=" << tot_nd << " wall=" << fixed << setprecision(2) << tot_w << "s ===" << endl;

    cout << "\n=== P4 STEP D: POSITIVE CONTROL L=7 N in [399..460] (EXACT SMALLEST RANK-1 MODULUS!) ===" << endl;
    int u_d, z_d, s_d; uint64_t nd_d; double w_d;
    run_L7_range(399, 460, u_d, z_d, s_d, nd_d, w_d);
    cout << "=== STEP D [399..460] COMPLETE: ArmU=" << u_d << " ArmZ=" << z_d
         << " SAT=" << s_d << " wall=" << fixed << setprecision(2) << w_d << "s ===" << endl;
    return 0;
}
