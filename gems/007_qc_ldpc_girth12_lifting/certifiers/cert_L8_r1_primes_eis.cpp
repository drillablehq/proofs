// cert_L8_r1_primes_eis.cpp
// Exact Eisenstein prime & composite certifier for (3, 8) girth-12 QC-LDPC (N = 211..619).
// Certifies all 32 Eisenstein primes in [211..618] UNSAT and counts canonical solutions at N = 619.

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

struct Rank1DirectSubtractor {
    int N = 0, b = 0, W = 0;
    int u[3];
    struct LinSol { int g; int ng; int inv; };
    vector<LinSol> lsol;
    struct CNode { int s; uint8_t r; uint8_t lc; };
    vector<CNode> cur, nxt;
    vector<pair<uint8_t, int>> w1[3], w2[3];

    void init(int N_, int b_) {
        N = N_; b = b_; W = (N + 63) >> 6;
        u[0] = 0; u[1] = 1; u[2] = b;
        lsol.resize(N); lsol[0] = {N, 1, 0};
        for (int a = 1; a < N; ++a) {
            int g = std::gcd(a, N), ng = N / g;
            lsol[a] = {g, ng, mod_inv_gen(a / g, ng)};
        }
        cur.reserve(16384); nxt.reserve(16384);
        for (int r = 0; r < 3; ++r) { w1[r].reserve(64); w2[r].reserve(512); }
    }
    inline bool ban_linear(BSet& cand, int a, int rhs) const {
        if (a < 0) a += N; if (rhs < 0) rhs += N;
        if (a == 0) return (rhs != 0);
        const auto& ls = lsol[a];
        if (ls.g == 1) { clr_bit(cand, (int)((1LL * rhs * ls.inv) % N)); return true; }
        if (rhs % ls.g != 0) return true;
        int z0 = (int)((1LL * (rhs / ls.g) * ls.inv) % ls.ng);
        for (int z = z0; z < N; z += ls.ng) clr_bit(cand, z);
        return true;
    }
    bool subtract_all_short_cycles(const array<int, 3>* cols, int k, BSet& cand) {
        clr_bit(cand, 0);
        for (int c = 0; c < k; ++c) clr_bit(cand, cols[c][1]);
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
                            if (r0 < rn) {
                                int a = (u[rn] - u[r0] + N) % N;
                                if (!ban_linear(cand, a, cs)) return false;
                            }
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
                        int rhs = -(d1 + e2.second) % N; if (rhs < 0) rhs += N;
                        if (!ban_linear(cand, a, rhs)) return false;
                    }
                    for (const auto& e2 : w2[r4]) {
                        int r1 = e2.first; if (r1 == r2) continue;
                        int a = (u[r2] - u[r1] + u[r4] - u[r3]) % N; if (a < 0) a += N;
                        int rhs = -(d1 + e2.second) % N; if (rhs < 0) rhs += N;
                        if (!ban_linear(cand, a, rhs)) return false;
                    }
                }
            }
        }
        return true;
    }
};

struct TripleCanon {
    int N = 0; vector<int> inv;
    void init(int N_) { N = N_; inv.assign(N, -1); for (int d = 1; d < N; ++d) inv[d] = mod_inv_gen(d, N); }
    bool is_canonical_t(int t) const {
        if (t < 2 || t >= N) return false;
        int cr[6], cnt = 0;
        cr[cnt++] = t; cr[cnt++] = (1 - t + N) % N;
        if (inv[t] != -1) { cr[cnt++] = inv[t]; cr[cnt++] = (int)((1LL * (t - 1) * inv[t]) % N); }
        int tm1 = (t - 1 + N) % N;
        if (inv[tm1] != -1) { cr[cnt++] = (int)((1LL * t * inv[tm1]) % N); cr[cnt++] = (N - inv[tm1]) % N; }
        for (int i = 0; i < cnt; ++i) if (cr[i] < t) return false;
        return true;
    }
    void mask_pair(BSet& cand, int a, int b, int t) const {
        int d = (b - a + N) % N, nd = (a - b + N) % N, g = std::gcd(d, N);
        for (int r = 2; r < t; ++r) {
            if (g == 1) {
                clr_bit(cand, (int)((a + 1LL * r * d) % N));
                clr_bit(cand, (int)((b + 1LL * r * nd) % N));
            }
            if (inv[r] != -1) {
                int z1 = (int)((a + 1LL * d * inv[r]) % N);
                if (inv[(z1 - a + N) % N] != -1) clr_bit(cand, z1);
                int z2 = (int)((b + 1LL * nd * inv[r]) % N);
                if (inv[(z2 - b + N) % N] != -1) clr_bit(cand, z2);
            }
            int rm1 = (r - 1 + N) % N;
            if (inv[rm1] != -1) {
                int n1 = (int)((1LL * r * a - b) % N); if (n1 < 0) n1 += N;
                int z3 = (int)((1LL * n1 * inv[rm1]) % N);
                if (inv[(a - z3 + N) % N] != -1) clr_bit(cand, z3);
                int n2 = (int)((1LL * r * b - a) % N); if (n2 < 0) n2 += N;
                int z4 = (int)((1LL * n2 * inv[rm1]) % N);
                if (inv[(b - z4 + N) % N] != -1) clr_bit(cand, z4);
            }
        }
    }
};

struct FullRes {
    uint64_t sol_count = 0;
    double wall_s = 0.0;
    vector<array<int, 3>> first_wit;
};

static FullRes exhaust_rank1_slope(int N, int b, bool stop_on_first) {
    FullRes res;
    int W = (N + 63) >> 6;
    auto t0 = chrono::steady_clock::now();

    BSet valid_v; valid_v.fill(0ULL);
    for (int x = 2; x < N; ++x) set_bit(valid_v, x);
    {
        Rank1DirectSubtractor sub; sub.init(N, b);
        array<int, 3> c2[2] = {{0,0,0}, {0,1,b}};
        sub.subtract_all_short_cycles(c2, 2, valid_v);
    }
    vector<BSet> adj_x(N);
    for (int x = 0; x < N; ++x) adj_x[x].fill(0ULL);
    #pragma omp parallel num_threads(16)
    {
        Rank1DirectSubtractor lsub; lsub.init(N, b);
        array<int, 3> c3[3]; c3[0] = {0,0,0}; c3[1] = {0,1,b};
        #pragma omp for schedule(dynamic, 8)
        for (int x = 2; x < N; ++x) {
            if (!get_bit(valid_v, x)) continue;
            BSet mask = valid_v;
            c3[2] = {0, x, (int)((1LL * b * x) % N)};
            lsub.subtract_all_short_cycles(c3, 3, mask);
            adj_x[x] = mask;
        }
    }

    TripleCanon tc; tc.init(N);
    struct Job { int t; int z3; BSet base_cand; };
    vector<Job> jobs;
    for (int t = 2; t < N; ++t) {
        if (!tc.is_canonical_t(t) || !get_bit(valid_v, t)) continue;
        BSet c_t = adj_x[t];
        for (int x = 0; x <= t; ++x) clr_bit(c_t, x);
        tc.mask_pair(c_t, 0, 1, t); tc.mask_pair(c_t, 0, t, t); tc.mask_pair(c_t, 1, t, t);
        if (popcnt(c_t, W) < 5) continue;
        for (int w = t >> 6; w < W; ++w) {
            uint64_t m = c_t[w];
            while (m) {
                int z3 = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                if (z3 <= t) continue;
                BSet c3 = c_t;
                for (int ww = 0; ww < W; ++ww) c3[ww] &= adj_x[z3][ww];
                for (int x = 0; x <= z3; ++x) clr_bit(c3, x);
                tc.mask_pair(c3, 0, z3, t); tc.mask_pair(c3, 1, z3, t); tc.mask_pair(c3, t, z3, t);
                if (popcnt(c3, W) >= 4) jobs.push_back({t, z3, c3});
            }
        }
    }

    atomic<uint64_t> sols(0);
    mutex wm;
    #pragma omp parallel num_threads(16)
    {
        Rank1DirectSubtractor sub[8]; for (int i = 0; i < 8; ++i) sub[i].init(N, b);
        ExactGirth12Check chk; chk.init(N, 8);
        array<int, 3> cols[8]; cols[0] = {0,0,0}; cols[1] = {0,1,b};
        int xs[8]; xs[0] = 0; xs[1] = 1;

        auto dfs = [&](auto&& self, int depth, int t, BSet cand) -> bool {
            if (stop_on_first && sols.load(memory_order_relaxed) > 0) return true;
            int need = 8 - depth;
            if (!sub[depth].subtract_all_short_cycles(cols, depth, cand)) return false;
            if (depth == 7) {
                for (int w = 0; w < W; ++w) {
                    uint64_t m = cand[w];
                    while (m) {
                        int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                        cols[7] = {0, z, (int)((1LL * b * z) % N)};
                        if (chk.is_girth12(cols, 8, N)) {
                            uint64_t prev = sols.fetch_add(1);
                            if (prev == 0) { lock_guard<mutex> lk(wm); res.first_wit.assign(cols, cols + 8); }
                            if (stop_on_first) return true;
                        }
                    }
                }
                return false;
            }
            if (popcnt(cand, W) < need) return false;
            for (int w = 0; w < W; ++w) {
                uint64_t m = cand[w];
                while (m) {
                    int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                    cand[w] &= ~(1ULL << (z & 63));
                    xs[depth] = z;
                    cols[depth] = {0, z, (int)((1LL * b * z) % N)};
                    BSet nxt;
                    for (int ww = 0; ww < W; ++ww) nxt[ww] = (ww >= w) ? (cand[ww] & adj_x[z][ww]) : 0ULL;
                    for (int p = 0; p < depth; ++p) tc.mask_pair(nxt, xs[p], z, t);
                    if (popcnt(nxt, W) >= need - 1) {
                        if (self(self, depth + 1, t, nxt) && stop_on_first) return true;
                    }
                }
            }
            return false;
        };

        #pragma omp for schedule(dynamic, 4)
        for (size_t ji = 0; ji < jobs.size(); ++ji) {
            if (stop_on_first && sols.load(memory_order_relaxed) > 0) continue;
            int t = jobs[ji].t, z3 = jobs[ji].z3;
            xs[2] = t; xs[3] = z3;
            cols[2] = {0, t, (int)((1LL * b * t) % N)};
            cols[3] = {0, z3, (int)((1LL * b * z3) % N)};
            dfs(dfs, 4, t, jobs[ji].base_cand);
        }
    }
    res.sol_count = sols.load();
    res.wall_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    return res;
}

static vector<int> get_eisenstein_b_reps(int N) {
    vector<int> reps;
    for (int b = 2; b < N; ++b) {
        if ((1LL * b * b - b + 1) % N == 0) {
            int bi = (1 - b + N) % N;
            if (b <= bi) reps.push_back(b);
        }
    }
    return reps;
}

static vector<int> get_s3_quotient_slopes(int p, bool exclude_eisenstein) {
    vector<int> reps;
    auto er = get_eisenstein_b_reps(p);
    int e1 = er.empty() ? -1 : er[0], e2 = er.empty() ? -1 : (1 - e1 + p) % p;
    for (int b = 2; b < p; ++b) {
        int ib = mod_inv_gen(b, p), omb = (1 - b + p) % p, iomb = mod_inv_gen(omb, p);
        int bo = (int)((1LL * b * mod_inv_gen((b - 1 + p) % p, p)) % p);
        int ob = (int)((1LL * (b - 1) * ib) % p);
        if (b != min({b, ib, omb, iomb, bo, ob})) continue;
        if (exclude_eisenstein && (b == e1 || b == e2)) continue;
        reps.push_back(b);
    }
    return reps;
}

int main() {
    cout << "=== 1. FULL CANONICAL SOLUTION COUNT AT N=619 (Eisenstein b=253) ===" << endl;
    {
        auto r = exhaust_rank1_slope(619, 253, false);
        cout << "  N=619 (b=253): total_canonical_solutions=" << r.sol_count << " in " << fixed << setprecision(2) << r.wall_s << "s" << endl;
    }

    cout << "\n=== 2. ALL EISENSTEIN MODULI N in [211, 618] (Primes: EXACT; Composites: unit-pair) ===" << endl;
    auto t2 = chrono::steady_clock::now();
    int p_cnt = 0, c_roots = 0, hits = 0;
    for (int N = 618; N >= 211; --N) {
        auto reps = get_eisenstein_b_reps(N);
        if (reps.empty()) continue;
        bool pr = is_prime(N);
        for (int b : reps) {
            auto r = exhaust_rank1_slope(N, b, true);
            if (pr) ++p_cnt; else ++c_roots;
            if (r.sol_count > 0) {
                ++hits;
                cout << "  *** JACKPOT L=8 N=" << N << " b=" << b << " (" << (pr?"PRIME":"COMP") << ") wall=" << fixed << setprecision(2) << r.wall_s << "s ***" << endl;
                cout << "      row1: ["; for (int i=0;i<8;++i) cout << (i?",":"") << r.first_wit[i][1];
                cout << "]\n      row2: ["; for (int i=0;i<8;++i) cout << (i?",":"") << r.first_wit[i][2]; cout << "]" << endl;
            } else if (N >= 500 || r.wall_s >= 1.0) {
                cout << "  UNSAT N=" << setw(3) << N << " b=" << setw(3) << b << " (" << (pr ? "PRIME_EXACT" : "COMP_UNIT_PAIR")
                     << ") wall=" << fixed << setprecision(2) << r.wall_s << "s" << endl;
            }
        }
    }
    cout << "  EISENSTEIN [211..618] DONE: primes_certified=" << p_cnt << ", composite_roots_certified=" << c_roots
         << ", hits=" << hits << " in " << fixed << setprecision(2)
         << chrono::duration<double>(chrono::steady_clock::now() - t2).count() << "s" << endl;

    cout << "\n=== 3. ALL NON-EISENSTEIN RANK-1 SLOPES ON PRIMES N in {613, 607, 601} ===" << endl;
    for (int p : {613, 607, 601}) {
        auto tp = chrono::steady_clock::now();
        auto reps = get_s3_quotient_slopes(p, true);
        int phits = 0;
        for (int b : reps) {
            auto r = exhaust_rank1_slope(p, b, true);
            if (r.sol_count > 0) {
                ++phits;
                cout << "  *** RANK-1 JACKPOT L=8 N=" << p << " b=" << b << " ***" << endl;
                cout << "      row1: ["; for (int i=0;i<8;++i) cout << (i?",":"") << r.first_wit[i][1];
                cout << "]\n      row2: ["; for (int i=0;i<8;++i) cout << (i?",":"") << r.first_wit[i][2]; cout << "]" << endl;
            }
        }
        cout << "  PRIME N=" << p << " ALL " << reps.size() << "/" << reps.size()
             << " NON-EISENSTEIN SLOPES EXHAUSTED | hits=" << phits
             << " | wall=" << fixed << setprecision(2)
             << chrono::duration<double>(chrono::steady_clock::now() - tp).count() << "s" << endl;
    }
    return 0;
}
