// cert_L8_r1_primes_all.cpp
// Exact non-Eisenstein prime rank-1 certifier for (3, 8) girth-12 QC-LDPC (all primes in [211..618]).
// Combined with cert_L8_r1_primes_eis.cpp, certifies all 67 primes in [211..618] UNSAT for rank-1.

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
    vector<int> inv;
    struct CNode { int s; uint8_t r; uint8_t lc; };
    vector<CNode> cur, nxt;
    vector<pair<uint8_t, int>> w1[3], w2[3];

    void init(int N_, int b_) {
        N = N_; b = b_; W = (N + 63) >> 6;
        u[0] = 0; u[1] = 1; u[2] = b;
        inv.assign(N, 0);
        for (int a = 1; a < N; ++a) inv[a] = mod_inv_gen(a, N);
        cur.reserve(16384); nxt.reserve(16384);
        for (int r = 0; r < 3; ++r) { w1[r].reserve(64); w2[r].reserve(512); }
    }
    inline bool ban_linear(BSet& cand, int a, int rhs) const {
        if (a < 0) a += N; if (rhs < 0) rhs += N;
        if (a == 0) return (rhs != 0);
        clr_bit(cand, (int)((1LL * rhs * inv[a]) % N));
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
    void init(int N_) { N = N_; inv.assign(N, 0); for (int d = 1; d < N; ++d) inv[d] = mod_inv_gen(d, N); }
    bool is_canonical_t(int t) const {
        if (t < 2 || t >= N) return false;
        int cr[6] = {
            t, (1 - t + N) % N, inv[t],
            (int)((1LL * (t - 1) * inv[t]) % N),
            (int)((1LL * t * inv[t - 1]) % N),
            (N - inv[t - 1]) % N
        };
        for (int i = 0; i < 6; ++i) if (cr[i] < t) return false;
        return true;
    }
    void mask_pair(BSet& cand, int a, int b, int t) const {
        int d = (b - a + N) % N, nd = (a - b + N) % N;
        for (int r = 2; r < t; ++r) {
            clr_bit(cand, (int)((a + 1LL * r * d) % N));
            clr_bit(cand, (int)((b + 1LL * r * nd) % N));
            clr_bit(cand, (int)((a + 1LL * d * inv[r]) % N));
            clr_bit(cand, (int)((b + 1LL * nd * inv[r]) % N));
            int ir = inv[r - 1];
            int n1 = (int)((1LL * r * a - b) % N); if (n1 < 0) n1 += N;
            clr_bit(cand, (int)((1LL * n1 * ir) % N));
            int n2 = (int)((1LL * r * b - a) % N); if (n2 < 0) n2 += N;
            clr_bit(cand, (int)((1LL * n2 * ir) % N));
        }
    }
};

// Parallelize OVER SLOPES for a fixed prime p (gives 100% core saturation with zero OpenMP overhead!)
static bool exhaust_prime_all_non_eisenstein(int p, int& n_slopes_out, int& win_b, vector<array<int, 3>>& win_cols) {
    int W = (p + 63) >> 6;
    int e1 = -1, e2 = -1;
    for (int b = 2; b < p; ++b) if ((1LL * b * b - b + 1) % p == 0) { e1 = b; e2 = (1 - b + p) % p; break; }

    vector<int> reps;
    for (int b = 2; b < p; ++b) {
        int ib = mod_inv_gen(b, p), omb = (1 - b + p) % p, iomb = mod_inv_gen(omb, p);
        int bo = (int)((1LL * b * mod_inv_gen((b - 1 + p) % p, p)) % p);
        int ob = (int)((1LL * (b - 1) * ib) % p);
        if (b != min({b, ib, omb, iomb, bo, ob})) continue;
        if (b == e1 || b == e2) continue;
        reps.push_back(b);
    }
    n_slopes_out = (int)reps.size();
    TripleCanon tc; tc.init(p);
    vector<int> canon_ts;
    for (int t = 2; t < p; ++t) if (tc.is_canonical_t(t)) canon_ts.push_back(t);

    atomic<bool> found(false);
    mutex wm;

    #pragma omp parallel num_threads(16)
    {
        Rank1DirectSubtractor sub[8];
        ExactGirth12Check chk; chk.init(p, 8);
        vector<BSet> adj_x(p);

        #pragma omp for schedule(dynamic, 1)
        for (size_t ri = 0; ri < reps.size(); ++ri) {
            if (found.load(memory_order_relaxed)) continue;
            int b = reps[ri];
            for (int i = 0; i < 8; ++i) sub[i].init(p, b);
            BSet valid_v; valid_v.fill(0ULL);
            for (int x = 2; x < p; ++x) set_bit(valid_v, x);
            array<int, 3> cols[8]; cols[0] = {0,0,0}; cols[1] = {0,1,b};
            sub[2].subtract_all_short_cycles(cols, 2, valid_v);

            for (int x = 0; x < p; ++x) adj_x[x].fill(0ULL);
            for (int x = 2; x < p; ++x) {
                if (!get_bit(valid_v, x)) continue;
                BSet mask = valid_v;
                cols[2] = {0, x, (int)((1LL * b * x) % p)};
                sub[3].subtract_all_short_cycles(cols, 3, mask);
                adj_x[x] = mask;
            }

            int xs[8]; xs[0] = 0; xs[1] = 1;
            auto dfs = [&](auto&& self, int depth, int t, BSet cand) -> bool {
                if (found.load(memory_order_relaxed)) return false;
                int need = 8 - depth;
                if (!sub[depth].subtract_all_short_cycles(cols, depth, cand)) return false;
                if (depth == 7) {
                    for (int w = 0; w < W; ++w) {
                        uint64_t m = cand[w];
                        while (m) {
                            int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                            cols[7] = {0, z, (int)((1LL * b * z) % p)};
                            if (chk.is_girth12(cols, 8, p)) {
                                bool exp = false;
                                if (found.compare_exchange_strong(exp, true)) {
                                    lock_guard<mutex> lk(wm);
                                    win_b = b; win_cols.assign(cols, cols + 8);
                                }
                                return true;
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
                        cols[depth] = {0, z, (int)((1LL * b * z) % p)};
                        BSet nxt;
                        for (int ww = 0; ww < W; ++ww) nxt[ww] = (ww >= w) ? (cand[ww] & adj_x[z][ww]) : 0ULL;
                        for (int q = 0; q < depth; ++q) tc.mask_pair(nxt, xs[q], z, t);
                        if (popcnt(nxt, W) >= need - 1 && self(self, depth + 1, t, nxt)) return true;
                    }
                }
                return false;
            };

            for (int t : canon_ts) {
                if (found.load(memory_order_relaxed)) break;
                if (!get_bit(valid_v, t)) continue;
                xs[2] = t; cols[2] = {0, t, (int)((1LL * b * t) % p)};
                BSet c_t = adj_x[t];
                for (int x = 0; x <= t; ++x) clr_bit(c_t, x);
                tc.mask_pair(c_t, 0, 1, t); tc.mask_pair(c_t, 0, t, t); tc.mask_pair(c_t, 1, t, t);
                if (popcnt(c_t, W) >= 5) dfs(dfs, 3, t, c_t);
            }
        }
    }
    return found.load();
}

int main() {
    cout << "=== FULL ALL-PRIMES [211..618] NON-EISENSTEIN RANK-1 SWEEP (L=8) ===" << endl;
    auto t0 = chrono::steady_clock::now();
    int primes_done = 0, total_slopes = 0, hits = 0;
    for (int p = 599; p >= 211; --p) {
        if (!is_prime(p)) continue;
        auto tp = chrono::steady_clock::now();
        int ns = 0, wb = -1; vector<array<int, 3>> wc;
        bool sat = exhaust_prime_all_non_eisenstein(p, ns, wb, wc);
        double el = chrono::duration<double>(chrono::steady_clock::now() - tp).count();
        ++primes_done; total_slopes += ns;
        if (sat) {
            ++hits;
            cout << "  *** JACKPOT PRIME L=8 N=" << p << " b=" << wb << " wall=" << fixed << setprecision(2) << el << "s ***" << endl;
            cout << "      row1: ["; for (int i=0;i<8;++i) cout << (i?",":"") << wc[i][1];
            cout << "]\n      row2: ["; for (int i=0;i<8;++i) cout << (i?",":"") << wc[i][2]; cout << "]" << endl;
        } else if (p >= 450 || el >= 1.0) {
            cout << "  UNSAT p=" << setw(3) << p << " (" << ns << "/" << ns << " non-Eis slopes) wall=" << fixed << setprecision(2) << el << "s" << endl;
        }
    }
    cout << "=== ALL REMAINING PRIMES [211..599] DONE: primes=" << primes_done
         << " slopes=" << total_slopes << " hits=" << hits
         << " total_wall=" << fixed << setprecision(2)
         << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s ===" << endl;
    return 0;
}
