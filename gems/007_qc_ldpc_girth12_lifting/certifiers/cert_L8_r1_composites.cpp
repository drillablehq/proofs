// cert_L8_r1_composites.cpp
// Exact composite rank-1 (Arm U + Arm Z) certifier for (3, 8) girth-12 QC-LDPC (all 341 composites in [211..618]).
// Completes the 408/408 all-moduli rank-1 exact optimality theorem N_min^{rank-1}(3, 8; g=12) = 619.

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
#include <set>
#include <vector>

using namespace std;

static bool is_prime(int n) {
    if (n < 2) return false;
    for (int d = 2; d * d <= n; ++d) if (n % d == 0) return false;
    return true;
}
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

static constexpr int MAXW = 10;
using BSet = array<uint64_t, MAXW>;
static inline void set_bit(BSet& s, int x) { s[x >> 6] |= (1ULL << (x & 63)); }
static inline void clr_bit(BSet& s, int x) { s[x >> 6] &= ~(1ULL << (x & 63)); }
static inline bool get_bit(const BSet& s, int x) { return (s[x >> 6] >> (x & 63)) & 1ULL; }
static inline int popcnt(const BSet& s, int W) { int c = 0; for (int w = 0; w < W; ++w) c += __builtin_popcountll(s[w]); return c; }

struct GeneralRank1Subtractor {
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
        if (g == 1) {
            clr_bit(cand, (int)((1LL * rhs * invred_tbl[a]) % N));
            return;
        }
        if (rhs % g != 0) return;
        int nr = nred_tbl[a];
        int x0 = (int)((1LL * (rhs / g) * invred_tbl[a]) % nr);
        for (int x = x0; x < N; x += nr) clr_bit(cand, x);
    }

    void subtract_short_cycles(const array<int, 3>* cols, int k, BSet& cand) {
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
        for (int r2 = 0; r2 < 3; ++r2) {
            for (const auto& e1 : w1[r2]) {
                int r3 = e1.first, d1 = e1.second;
                for (int r4 = 0; r4 < 3; ++r4) {
                    if (r4 == r3) continue;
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
        set<int> seen_keys;
        for (int d = 2; d * L <= N; ++d) {
            if (N % d != 0) continue;
            for (int r2 = 1; r2 < N; ++r2) {
                if (r2 == d) continue;
                if (std::gcd(d, r2) != 1) continue; // Primitive only: gcd(r1,r2,N)=g>1 is exact disconnected g-cover of N/g (covered at N/g or < Moore 211!)
                int d21 = (r2 - d + N) % N;
                if (N / std::gcd(r2, N) < L || N / std::gcd(d21, N) < L) continue;
                int ck = canon_key(d, r2);
                if (seen_keys.insert(ck).second) res.push_back({ck / N, ck % N});
            }
        }
    }
    return res;
}

static inline bool is_eisenstein_pair(int N, int r1, int r2) {
    long long v = (1LL * r2 * r2 - 1LL * r1 * r2 + 1LL * r1 * r1) % N;
    return v == 0;
}

static bool solve_pair_exact(int N, int r1, int r2, int L, bool find_all, bool parallel_t,
                             uint64_t& sol_count, vector<array<int, 3>>& witness, uint64_t& nodes) {
    int W = (N + 63) >> 6;
    sol_count = 0; nodes = 0;
    vector<int> gN(N); for (int x = 0; x < N; ++x) gN[x] = std::gcd(x, N);
    vector<int> invU(N, -1); for (int x = 1; x < N; ++x) if (gN[x] == 1) invU[x] = mod_inv_gen(x, N);

    if (find_all) {
        GeneralRank1Subtractor sub[9];
        for (int i = 0; i <= L; ++i) { sub[i].init_N(N); sub[i].set_pair(r1, r2); }
        ExactGirth12Check chk; chk.init(N, L);
        array<int, 3> cols[9]; cols[0] = {0, 0, 0};
        BSet base_cand; base_cand.fill(0ULL);
        for (int x = 1; x < N; ++x) set_bit(base_cand, x);
        sub[1].subtract_short_cycles(cols, 1, base_cand);
        auto dfs = [&](auto&& self, int depth, int min_x, BSet cand) -> void {
            ++nodes;
            int need = L - depth;
            if (depth > 1) sub[depth].subtract_short_cycles(cols, depth, cand);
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
                            if (witness.empty()) witness.assign(cols, cols + L);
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
        dfs(dfs, 1, 1, base_cand);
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

    // Count distinct prime factors of N
    int distinct_primes = 0;
    {
        int tmp = N;
        for (int p = 2; p * p <= tmp; ++p) {
            if (tmp % p == 0) { ++distinct_primes; while (tmp % p == 0) tmp /= p; }
        }
        if (tmp > 1) ++distinct_primes;
    }

    vector<int> divs;
    for (int d = 1; d < N; ++d) {
        if (N % d != 0) continue;
        // Exact 2-equivalence-relation theorem: if N has <= 2 distinct prime factors, any C with d_min > 1
        // has gcd(C, N) > 1 (exact disconnected cover of N/p, already checked at N/p or < Moore bound!).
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
        {
            ExactGirth12Check chk2; chk2.init(N, 2);
            if (!chk2.is_girth12(c01, 2, N)) continue;
        }
        BSet valid_v; valid_v.fill(0ULL);
        for (int x = 1; x < N; ++x) {
            if (x == d_min || gN[x] < d_min || gN[(x - d_min + N) % N] < d_min) continue;
            set_bit(valid_v, x);
        }
        {
            GeneralRank1Subtractor s2; s2.init_N(N); s2.set_pair(r1, r2);
            s2.subtract_short_cycles(c01, 2, valid_v);
        }
        if (popcnt(valid_v, W) < L - 2) continue;

        vector<BSet> adj_x(N);
        vector<uint8_t> ok3(N, 0);
        for (int x = 0; x < N; ++x) adj_x[x].fill(0ULL);
        #pragma omp parallel for schedule(dynamic, 8) num_threads(16) if(parallel_t)
        for (int x = 1; x < N; ++x) {
            if (!get_bit(valid_v, x)) continue;
            GeneralRank1Subtractor s3; s3.init_N(N); s3.set_pair(r1, r2);
            ExactGirth12Check chk3; chk3.init(N, 3);
            BSet mask = valid_v;
            array<int, 3> c3[3] = {c01[0], c01[1], {0, (int)((1LL * r1 * x) % N), (int)((1LL * r2 * x) % N)}};
            if (!chk3.is_girth12(c3, 3, N)) continue;
            ok3[x] = 1;
            s3.subtract_short_cycles(c3, 3, mask);
            if (d_min > 1) {
                for (int y = 1; y < N; ++y) if (get_bit(mask, y) && gN[(y - x + N) % N] < d_min) clr_bit(mask, y);
            }
            adj_x[x] = mask;
        }
        for (int x = 1; x < N; ++x) if (get_bit(valid_v, x) && !ok3[x]) clr_bit(valid_v, x);

        // Build list of outer branches (t for d_min==1, x for d_min>1)
        vector<int> roots;
        if (d_min == 1) {
            for (int t = 2; t < N; ++t) {
                if (!get_bit(valid_v, t)) continue;
                int cr_min = min(t, (1 - t + N) % N);
                if (invU[t] > 0) {
                    cr_min = min(cr_min, invU[t]);
                    cr_min = min(cr_min, (int)((1LL * (t - 1) * invU[t]) % N));
                }
                if (invU[t - 1] > 0) {
                    cr_min = min(cr_min, (int)((1LL * t * invU[t - 1]) % N));
                    cr_min = min(cr_min, (N - invU[t - 1]) % N);
                }
                if (cr_min < t) continue;
                roots.push_back(t);
            }
        } else {
            for (int x = 1; x < N; ++x) {
                if (!get_bit(valid_v, x)) continue;
                // Exact primitivity filter for d_min > 1: C cannot have all elements divisible by smallest prime p | d_min
                // (otherwise exact disconnected p-cover of N/p!). Pick first c_2 with x % p != 0!
                int p_small = d_min;
                for (int q = 2; q * q <= p_small; ++q) if (p_small % q == 0) { p_small = q; break; }
                if (x % p_small == 0) continue;
                roots.push_back(x);
            }
        }

        auto run_root = [&](int root_val, GeneralRank1Subtractor* sub, ExactGirth12Check& chk) {
            if (found.load(memory_order_relaxed)) return;
            array<int, 3> cols[9]; int xs[9];
            cols[0] = c01[0]; cols[1] = c01[1]; xs[0] = 0; xs[1] = d_min;
            xs[2] = root_val;
            cols[2] = {0, (int)((1LL * r1 * root_val) % N), (int)((1LL * r2 * root_val) % N)};
            BSet c_r = adj_x[root_val];
            if (d_min == 1) {
                for (int x = 0; x <= root_val; ++x) clr_bit(c_r, x);
                mask_unit_pair(c_r, 0, 1, root_val);
                mask_unit_pair(c_r, 0, root_val, root_val);
                mask_unit_pair(c_r, 1, root_val, root_val);
            } else {
                // root_val is the SMALLEST element in C not divisible by p_small:
                // so forbid any smaller non-p_small-divisible element (avoid duplicates), while keeping all p_small-divisible elements!
                int p_small = d_min;
                for (int q = 2; q * q <= p_small; ++q) if (p_small % q == 0) { p_small = q; break; }
                clr_bit(c_r, root_val);
                for (int x = 1; x < root_val; ++x) if (x % p_small != 0) clr_bit(c_r, x);
            }
            if (popcnt(c_r, W) < L - 3) return;
            uint64_t lnodes = 0;
            auto dfs = [&](auto&& self, int depth, BSet cand) -> bool {
                if (found.load(memory_order_relaxed)) return false;
                ++lnodes;
                int need = L - depth;
                if (depth >= 4) {
                    sub[depth].subtract_short_cycles(cols, depth, cand);
                }
                if (popcnt(cand, W) < need) return false;
                if (depth == L - 1) {
                    for (int w = 0; w < W; ++w) {
                        uint64_t m = cand[w];
                        while (m) {
                            int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                            cols[L - 1] = {0, (int)((1LL * r1 * z) % N), (int)((1LL * r2 * z) % N)};
                            if (chk.is_girth12(cols, L, N)) {
                                bool exp = false;
                                if (found.compare_exchange_strong(exp, true)) {
                                    lock_guard<mutex> lk(wm); witness.assign(cols, cols + L);
                                }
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
                        if (d_min == 1) {
                            for (int q = 0; q < depth; ++q) mask_unit_pair(nxt, xs[q], z, root_val);
                        }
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
                GeneralRank1Subtractor sub[9];
                for (int i = 0; i <= L; ++i) { sub[i].init_N(N); sub[i].set_pair(r1, r2); }
                ExactGirth12Check chk; chk.init(N, L);
                #pragma omp for schedule(dynamic, 1)
                for (size_t ri = 0; ri < roots.size(); ++ri) run_root(roots[ri], sub, chk);
            }
        } else {
            GeneralRank1Subtractor sub[9];
            for (int i = 0; i <= L; ++i) { sub[i].init_N(N); sub[i].set_pair(r1, r2); }
            ExactGirth12Check chk; chk.init(N, L);
            for (int rv : roots) {
                run_root(rv, sub, chk);
                if (found.load()) break;
            }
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
        if (cols[1][1] == 0 || cols[1][2] == 0 || cols[1][1] == cols[1][2]) continue;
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

int main(int argc, char** argv) {
    bool armZ_only = (argc > 1 && string(argv[1]) == "--armZ");
    int z_Nlo = (argc > 2) ? atoi(argv[2]) : 211;
    int z_Nhi = (argc > 3) ? atoi(argv[3]) : 618;
    double z_bud_s = (argc > 4) ? atof(argv[4]) : 300.0;
    if (!armZ_only) {
    cout << "=== P4 STEP 0: EVEN-N UNIT-PAIR LEMMA & SOUNDNESS CALIBRATION ===" << endl;
    int even_unit_pairs = 0;
    for (int N = 212; N <= 618; N += 2)
        for (int s = 1; s < N; ++s)
            if (std::gcd(s, N) == 1 && std::gcd(s - 1, N) == 1) ++even_unit_pairs;
    cout << "  Even-N Lemma [212..618]: unit pairs = " << even_unit_pairs << " (MUST BE 0)" << endl;

    int cal_pairs = 0, cal_count_disc = 0, cal_sat_disc = 0, cal_z_sat = 0, cal_u_sat = 0;
    auto tc0 = chrono::steady_clock::now();
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:cal_pairs,cal_count_disc,cal_sat_disc,cal_z_sat,cal_u_sat) num_threads(16)
    for (int N = 43; N <= 73; ++N) {
        for (int mode = 0; mode <= 1; ++mode) {
            auto rps = get_canonical_rpairs(N, 4, mode);
            for (auto [r1, r2] : rps) {
                ++cal_pairs;
                uint64_t raw_cnt = raw_brute_L4(N, r1, r2);
                uint64_t sub_cnt = 0, nds = 0, c2 = 0, nds2 = 0;
                vector<array<int, 3>> wit1, wit2;
                solve_pair_exact(N, r1, r2, 4, true, false, sub_cnt, wit1, nds);
                if (raw_cnt != sub_cnt) ++cal_count_disc;
                bool sat_canon = solve_pair_exact(N, r1, r2, 4, false, false, c2, wit2, nds2);
                if ((raw_cnt > 0) != sat_canon) ++cal_sat_disc;
                if (raw_cnt > 0) { if (mode == 0) ++cal_u_sat; else ++cal_z_sat; }
            }
        }
    }
    cout << "  L=4 Calibration [43..73] (Arm U + Arm Z): pairs=" << cal_pairs
         << " | U_SAT=" << cal_u_sat << " Z_SAT=" << cal_z_sat
         << " | count_mismatches=" << cal_count_disc << " | canon_SAT_mismatches=" << cal_sat_disc
         << " | wall=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - tc0).count() << "s" << endl;

    // Positive control L=8 N=619 (parallel over t!) + 3 regression primes (617, 613, 607)
    {
        auto t6 = chrono::steady_clock::now();
        uint64_t sc = 0, nd = 0; vector<array<int, 3>> wit;
        bool sat619 = solve_pair_exact(619, 1, 253, 8, false, true, sc, wit, nd);
        cout << "  Positive control L=8 N=619 (1,253): SAT=" << sat619 << " nodes=" << nd
             << " wall=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - t6).count() << "s" << endl;
        if (!sat619) { cout << "ABORT: N=619 positive control failed!" << endl; return 1; }
        cout << "    row1=["; for (int i=0;i<8;++i) cout << (i?",":"") << wit[i][1];
        cout << "] row2=["; for (int i=0;i<8;++i) cout << (i?",":"") << wit[i][2]; cout << "]" << endl;

        for (int rp : {617, 613, 607}) {
            auto tr = chrono::steady_clock::now();
            auto rps = get_canonical_rpairs(rp, 8, 0);
            vector<pair<int,int>> eis, non_eis;
            for (auto p : rps) { if (is_eisenstein_pair(rp, p.first, p.second)) eis.push_back(p); else non_eis.push_back(p); }
            atomic<int> hits(0);
            #pragma omp parallel for schedule(dynamic, 1) num_threads(16)
            for (size_t i = 0; i < non_eis.size(); ++i) {
                uint64_t sc2 = 0, nd2 = 0; vector<array<int, 3>> w2;
                if (solve_pair_exact(rp, non_eis[i].first, non_eis[i].second, 8, false, false, sc2, w2, nd2)) hits.fetch_add(1);
            }
            for (auto p : eis) {
                uint64_t sc2 = 0, nd2 = 0; vector<array<int, 3>> w2;
                if (solve_pair_exact(rp, p.first, p.second, 8, false, true, sc2, w2, nd2)) hits.fetch_add(1);
            }
            cout << "  Regression prime L=8 p=" << rp << " (" << rps.size() << " slopes, eis=" << eis.size()
                 << "): hits=" << hits.load() << " wall=" << fixed << setprecision(2)
                 << chrono::duration<double>(chrono::steady_clock::now() - tr).count() << "s" << endl;
        }
    }

    if (even_unit_pairs != 0 || cal_count_disc != 0 || cal_sat_disc != 0) {
        cout << "ABORT: calibration failed!" << endl; return 1;
    }

    // === ARM U: ALL ODD COMPOSITES IN [211..617] (BOTH non-Eisenstein AND Eisenstein!) ===
    cout << "\n=== P4 ARM U: ALL ODD COMPOSITES N in [211..617] (L=8 Unit-Pair Rank-1) ===" << endl;
    auto tu0 = chrono::steady_clock::now();
    vector<pair<int, pair<int,int>>> u_non_eis, u_eis;
    int u_moduli = 0;
    for (int N = 617; N >= 211; N -= 2) {
        if (is_prime(N)) continue;
        auto rps = get_canonical_rpairs(N, 8, 0);
        if (!rps.empty()) ++u_moduli;
        for (auto rp : rps) {
            if (is_eisenstein_pair(N, rp.first, rp.second)) u_eis.push_back({N, rp});
            else u_non_eis.push_back({N, rp});
        }
    }
    cout << "  Odd-composite moduli with unit pairs: " << u_moduli
         << " | non-Eis jobs: " << u_non_eis.size() << " | Eis jobs: " << u_eis.size() << endl;

    atomic<int> u_done(0), u_sat(0);
    atomic<uint64_t> u_nodes(0);
    mutex pm;
    #pragma omp parallel for schedule(dynamic, 1) num_threads(16)
    for (size_t i = 0; i < u_non_eis.size(); ++i) {
        int N = u_non_eis[i].first, r1 = u_non_eis[i].second.first, r2 = u_non_eis[i].second.second;
        uint64_t sc = 0, nd = 0; vector<array<int, 3>> wit;
        bool sat = solve_pair_exact(N, r1, r2, 8, false, false, sc, wit, nd);
        u_nodes.fetch_add(nd, memory_order_relaxed);
        int d = u_done.fetch_add(1) + 1;
        if (sat) {
            u_sat.fetch_add(1);
            lock_guard<mutex> lk(pm);
            cout << "  *** JACKPOT ARM U L=8 N=" << N << " (r1=" << r1 << ", r2=" << r2 << ") ***" << endl;
            cout << "      row1=["; for (int c=0;c<8;++c) cout << (c?",":"") << wit[c][1];
            cout << "]\n      row2=["; for (int c=0;c<8;++c) cout << (c?",":"") << wit[c][2]; cout << "]" << endl;
        }
        if (d % 1000 == 0 || d == (int)u_non_eis.size()) {
            lock_guard<mutex> lk(pm);
            cout << "  [Arm U non-Eis] " << d << "/" << u_non_eis.size()
                 << " | sat=" << u_sat.load() << " nodes=" << u_nodes.load()
                 << " | wall=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - tu0).count() << "s" << endl;
        }
    }
    for (size_t i = 0; i < u_eis.size(); ++i) {
        int N = u_eis[i].first, r1 = u_eis[i].second.first, r2 = u_eis[i].second.second;
        uint64_t sc = 0, nd = 0; vector<array<int, 3>> wit;
        bool sat = solve_pair_exact(N, r1, r2, 8, false, true, sc, wit, nd);
        u_nodes.fetch_add(nd, memory_order_relaxed);
        if (sat) {
            u_sat.fetch_add(1);
            cout << "  *** JACKPOT ARM U (EIS) L=8 N=" << N << " (r1=" << r1 << ", r2=" << r2 << ") ***" << endl;
        }
    }
    cout << "=== ARM U COMPLETE: moduli=" << u_moduli << " jobs=" << (u_non_eis.size() + u_eis.size())
         << " SAT=" << u_sat.load() << " TIMEOUT=0 wall=" << fixed << setprecision(2)
         << chrono::duration<double>(chrono::steady_clock::now() - tu0).count() << "s ===" << endl;
    } // end if (!armZ_only)

    // === ARM Z: ALL COMPOSITE N IN [z_Nlo..z_Nhi] ASCENDING (ODD + EVEN, PRIMITIVE ZERO-DIVISOR RANK-1) ===
    cout << "\n=== P4 ARM Z: COMPOSITE N in [" << z_Nlo << ".." << z_Nhi << "] ASCENDING (L=8 Primitive Zero-Divisor Rank-1) ===" << endl;
    auto tz0 = chrono::steady_clock::now();
    int z_moduli_closed = 0, z_moduli_tot = 0, z_sat_tot = 0, z_jobs_done = 0, z_last_closed_N = z_Nlo - 1;
    uint64_t z_nodes_tot = 0;
    for (int N = z_Nlo; N <= z_Nhi; ++N) {
        if (is_prime(N)) { if (z_last_closed_N == N - 1) z_last_closed_N = N; continue; }
        auto rps = get_canonical_rpairs(N, 8, 1);
        ++z_moduli_tot;
        if (rps.empty()) { ++z_moduli_closed; if (z_last_closed_N == N - 1) z_last_closed_N = N; continue; }
        if (z_bud_s > 0 && chrono::duration<double>(chrono::steady_clock::now() - tz0).count() > z_bud_s) {
            cout << "  [Arm Z budget " << z_bud_s << "s reached before N=" << N << "]" << endl;
            break;
        }
        atomic<int> m_sat(0);
        atomic<uint64_t> m_nodes(0);
        mutex pm;
        #pragma omp parallel for schedule(dynamic, 1) num_threads(16)
        for (size_t i = 0; i < rps.size(); ++i) {
            int r1 = rps[i].first, r2 = rps[i].second;
            uint64_t sc = 0, nd = 0; vector<array<int, 3>> wit;
            bool sat = solve_pair_exact(N, r1, r2, 8, false, false, sc, wit, nd);
            m_nodes.fetch_add(nd, memory_order_relaxed);
            if (sat) {
                m_sat.fetch_add(1);
                lock_guard<mutex> lk(pm);
                cout << "  *** JACKPOT ARM Z L=8 N=" << N << " (r1=" << r1 << ", r2=" << r2 << ") ***" << endl;
                cout << "      row1=["; for (int c=0;c<8;++c) cout << (c?",":"") << wit[c][1];
                cout << "]\n      row2=["; for (int c=0;c<8;++c) cout << (c?",":"") << wit[c][2]; cout << "]" << endl;
            }
        }
        ++z_moduli_closed;
        if (z_last_closed_N == N - 1) z_last_closed_N = N;
        z_sat_tot += m_sat.load();
        z_jobs_done += (int)rps.size();
        z_nodes_tot += m_nodes.load();
        if (N % 5 == 0 || N >= 610 || N == z_Nhi) {
            cout << "  [Arm Z] closed through N=" << N << " | moduli=" << z_moduli_closed
                 << " jobs=" << z_jobs_done << " sat=" << z_sat_tot << " nodes=" << z_nodes_tot
                 << " | wall=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - tz0).count() << "s" << endl;
        }
    }
    cout << "=== ARM Z COMPLETE: closed_contiguous=[" << z_Nlo << ".." << z_last_closed_N << "] | composite_moduli_closed=" << z_moduli_closed
         << " | jobs_done=" << z_jobs_done << " | SAT=" << z_sat_tot
         << " | wall=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - tz0).count() << "s ===" << endl;
    return 0;
}
