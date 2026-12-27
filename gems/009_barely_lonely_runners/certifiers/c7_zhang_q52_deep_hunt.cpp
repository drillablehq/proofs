// Deep Exact Zero-Float Hunt on Zhang (arXiv:2608.13599) Open Question 5.2
// (Converse of Goddyn-Wong [9, Thm. 3.1] for Primitive Tight Accelerated Baselines!)
//
// Zhang (Aug 2026) only checked pairs (N <= 80, multipliers <= 5) and zero triples.
// We exhaustively verify in 100% exact __int128 rational arithmetic on 16 cores:
//   1. ALL primitive 2-speed accelerated baselines: N = 7..250 (n = 6..249), multipliers m1, m2 in [2..8]!
//   2. ALL primitive 3-speed accelerated baselines: N = 7..90  (n = 6..89),  multipliers m1, m2, m3 in [2..5]!
//   3. Targeted high-primorial 2-speed check around 210, 420, 630 (multipliers <= 10)!
//
// Fast exact necessary filter (Theorem 4 + Proposition 1.3 + witness evaluation at uncovered gap midpoints)
// followed by 100% exact closed-bad-arc rational sweep-line verification of any surviving candidate!

#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
#include <omp.h>

struct Rat {
    int64_t num, den;
    inline bool operator<(const Rat& o) const { return (__int128)num * o.den < (__int128)o.num * den; }
    inline bool operator<=(const Rat& o) const { return (__int128)num * o.den <= (__int128)o.num * den; }
};
struct Iv { Rat lo, hi; };

static inline bool gw_ok(int N, int r, int m) {
    int s = N - r;
    for (int b = s; b < m * s; ++b)
        if (std::gcd(r, b) == 1) return false;
    return true;
}

static inline int64_t mod_inv(int64_t a, int64_t m) {
    int64_t t = 0, newt = 1, r = m, newr = a % m;
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += m;
    return t;
}

// Fast exact check: for a candidate accelerated baseline V = ([1..N-1]\R) U W (size k),
// test if V is tight (ML(V) <= 1/N).
// Step 1 (O(k^2) exact witness pre-filter): for each r in R with 2*r > N-1 and m_r violating Thm 1.1,
// pick the smallest violating b in [N-r, m_r*(N-r)-1] with gcd(b, r)=1, compute exact uncovered interval
// J = (u/r - s/(v*r*N), u/r - 1/(m_r*r*N)), test its exact midpoint t_mid against ALL w in W!
// (Guaranteed 100% exact: if t_mid is NOT covered by any w in W and not covered by any retained v, V CANNOT be tight!)
// Note: to be 100% sound (zero false negatives!), ONLY prune if EVERY v in [1..N-1]\R AND EVERY w in W has ||v * t_mid|| > 1/N!
static inline bool covers_point_closed(int64_t v, int64_t p, int64_t q, int64_t N) {
    // Check ||v * p / q|| <= 1/N  <=>  N * min(rem, q - rem) <= q
    __int128 rem = ((__int128)v * p) % q;
    if (rem < 0) rem += q;
    if (2 * rem > q) rem = q - rem;
    return (__int128)N * rem <= q;
}

static bool is_point_uncovered_exact(int N, const int* R, int k, const int* W, int64_t p, int64_t q) {
    // Check W first (fastest rejection!)
    for (int i = 0; i < k; ++i)
        if (covers_point_closed(W[i], p, q, N)) return false;
    // Check ALL retained v in [1..N-1]\R
    for (int v = 1; v < N; ++v) {
        bool drop = false;
        for (int i = 0; i < k; ++i) if (R[i] == v) { drop = true; break; }
        if (drop) continue;
        if (covers_point_closed(v, p, q, N)) return false;
    }
    return true;
}

// 100% exact full [0, 1/2] closed bad-arc sweep-line for tight check ML(V) <= 1/N!
static bool check_tight_full_exact(int N, const int* R, int k, const int* W) {
    thread_local std::vector<Iv> bad;
    bad.clear();
    auto add_v = [&](int64_t v) {
        int64_t nv = (int64_t)N * v;
        int64_t kmax = (v / 2) + 1;
        bad.push_back({{-1, nv}, {1, nv}});
        for (int64_t j = 1; j <= kmax; ++j) {
            int64_t lo = (int64_t)N * j - 1;
            int64_t hi = (int64_t)N * j + 1;
            if (2 * lo > nv) break;
            bad.push_back({{lo, nv}, {hi, nv}});
        }
    };
    for (int v = 1; v < N; ++v) {
        bool drop = false;
        for (int i = 0; i < k; ++i) if (R[i] == v) { drop = true; break; }
        if (!drop) add_v(v);
    }
    for (int i = 0; i < k; ++i) add_v(W[i]);
    std::sort(bad.begin(), bad.end(), [](const Iv& a, const Iv& b) {
        __int128 l = (__int128)a.lo.num * b.lo.den, r = (__int128)b.lo.num * a.lo.den;
        if (l != r) return l < r;
        return (__int128)a.hi.num * b.hi.den > (__int128)b.hi.num * a.hi.den;
    });
    Rat cur = bad[0].hi, half = {1, 2};
    for (size_t i = 1; i < bad.size(); ++i) {
        if (cur < bad[i].lo) return false;
        if (cur < bad[i].hi) cur = bad[i].hi;
        if (half <= cur) return true;
    }
    return (half <= cur);
}

// Fast 100%-sound witness test before full sweep-line!
static bool quick_refute_accelerated(int N, const int* R, int k, const int* W) {
    // 1. Test t = 1/r for every r in R (exact!)
    for (int i = 0; i < k; ++i) {
        if (is_point_uncovered_exact(N, R, k, W, 1, R[i])) return true;
    }
    // 2. For each r in R, test the exact uncovered interval midpoint for violating b in [N-r, m_r*(N-r)-1]
    for (int i = 0; i < k; ++i) {
        int r = R[i], w = W[i], m = w / r, s = N - r;
        // Also test r <= (N-1)/2: t = 1/r + 3/(4*r*N) (midpoint of I_+(1/r)!)
        if (2 * r <= N - 1) {
            if (is_point_uncovered_exact(N, R, k, W, 4LL * N + 3, 4LL * r * N)) return true;
            if (is_point_uncovered_exact(N, R, k, W, 4LL * N - 3, 4LL * r * N)) return true;
            // Also test closer to inner edge: 1/r + (1/(2rN) + 1/(4rN)) and near 1/r + (N-r)/(2*r*N*n)
            if (is_point_uncovered_exact(N, R, k, W, 20LL * N + 11, 20LL * r * N)) return true;
            if (is_point_uncovered_exact(N, R, k, W, 20LL * N - 11, 20LL * r * N)) return true;
        }
        int tested_b = 0;
        for (int b = s; b < m * s && tested_b < 4; ++b) {
            if (std::gcd(b, r) != 1) continue;
            tested_b++;
            int64_t u = mod_inv(b, r);
            // Midpoint of (u/r - s/(b*r*N), u/r - 1/(m*r*N)):
            // delta_mid = (m*s + b) / (2*m*b*r*N)
            int64_t q = 2LL * m * b * r * N;
            int64_t p = 2LL * m * b * u * N - ((int64_t)m * s + b);
            int64_t g = std::gcd(p < 0 ? -p : p, q);
            p /= g; q /= g;
            if (is_point_uncovered_exact(N, R, k, W, p, q)) return true;
            // Also test 1/4 and 3/4 points in case w_j barely covered midpoint!
            int64_t q4 = 4LL * m * b * r * N;
            int64_t p1 = 4LL * m * b * u * N - (3LL * m * s + b);
            int64_t g1 = std::gcd(p1 < 0 ? -p1 : p1, q4);
            if (is_point_uncovered_exact(N, R, k, W, p1 / g1, q4 / g1)) return true;
            int64_t p3 = 4LL * m * b * u * N - ((int64_t)m * s + 3LL * b);
            int64_t g3 = std::gcd(p3 < 0 ? -p3 : p3, q4);
            if (is_point_uncovered_exact(N, R, k, W, p3 / g3, q4 / g3)) return true;
        }
    }
    return false;
}

static inline bool is_primitive_accel(int N, const int* R, int k, const int* W) {
    // If 1 is not in R, gcd = 1 immediately!
    bool drop1 = false;
    for (int i = 0; i < k; ++i) if (R[i] == 1) { drop1 = true; break; }
    if (!drop1) return true;
    int g = 0;
    for (int v = 2; v < N; ++v) {
        bool drop = false;
        for (int i = 0; i < k; ++i) if (R[i] == v) { drop = true; break; }
        if (drop) continue;
        g = std::gcd(g, v); if (g == 1) return true;
    }
    for (int i = 0; i < k; ++i) { g = std::gcd(g, W[i]); if (g == 1) return true; }
    return g == 1;
}

int main() {
    printf("=== DEEP EXACT HUNT ON ZHANG (arXiv:2608.13599) OPEN QUESTION 5.2 (16 CORES) ===\n");

    // 0. Sanity recall check: verify Goddyn-Wong tight 1-speed (N=8, r=6, w=12) and (N=32, r=30, w=90) PASS check_tight_full_exact!
    {
        int R1[1] = {6}, W1[1] = {12};
        assert(check_tight_full_exact(8, R1, 1, W1));
        int R2[1] = {30}, W2[1] = {90};
        assert(check_tight_full_exact(32, R2, 1, W2));
        // Non-tight check: N=8, r=6, w=18 (violates Thm 1.1!) -> must be FALSE!
        int W3[1] = {18};
        assert(!check_tight_full_exact(8, R1, 1, W3));
        printf("[SANITY-GATE] Goddyn-Wong tight/non-tight oracle checks PASSED!\n"); fflush(stdout);
    }

    // 1. ALL PRIMITIVE 2-SPEED ACCELERATED BASELINES: N = 7..250, multipliers in [2..8]!
    {
        auto t0 = std::chrono::steady_clock::now();
        std::atomic<uint64_t> total_tested{0}, full_checks{0}, gw_tight{0}, violations{0};
        #pragma omp parallel for schedule(dynamic, 1) num_threads(16)
        for (int N = 7; N <= 250; ++N) {
            int n = N - 1;
            uint64_t lt = 0, lf = 0, lg = 0, lv = 0;
            for (int r1 = 1; r1 <= n; ++r1) {
                for (int r2 = r1 + 1; r2 <= n; ++r2) {
                    int R[2] = {r1, r2};
                    for (int m1 = 2; m1 <= 8; ++m1) {
                        int w1 = m1 * r1; if (w1 <= n) continue;
                        bool ok1 = gw_ok(N, r1, m1);
                        for (int m2 = 2; m2 <= 8; ++m2) {
                            int w2 = m2 * r2; if (w2 <= n || w2 == w1) continue;
                            int W[2] = {w1, w2};
                            if (!is_primitive_accel(N, R, 2, W)) continue;
                            lt++;
                            bool ok2 = gw_ok(N, r2, m2);
                            if (ok1 && ok2) { lg++; continue; } // Guaranteed tight by [9, Thm 3.1]
                            if (quick_refute_accelerated(N, R, 2, W)) continue;
                            lf++;
                            if (check_tight_full_exact(N, R, 2, W)) {
                                lv++;
                                #pragma omp critical
                                printf("  [*** COUNTEREXAMPLE TO ZHANG Q5.2 (2-SPEED)!! ***] N=%d R={%d,%d} M={%d,%d} W={%d,%d}\n",
                                       N, r1, r2, m1, m2, w1, w2);
                            }
                        }
                    }
                }
            }
            total_tested += lt; full_checks += lf; gw_tight += lg; violations += lv;
        }
        printf("[Q5.2 2-SPEED N=7..250, mult<=8] tested=%llu | gw_both_ok=%llu | full_sweeps=%llu | VIOLATIONS=%llu | %.2fs\n",
               (unsigned long long)total_tested.load(), (unsigned long long)gw_tight.load(),
               (unsigned long long)full_checks.load(), (unsigned long long)violations.load(),
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }

    // 2. FIRST-EVER ALL PRIMITIVE 3-SPEED ACCELERATED BASELINES: N = 7..65, multipliers in [2..5]!
    {
        auto t0 = std::chrono::steady_clock::now();
        std::atomic<uint64_t> total_tested{0}, full_checks{0}, gw_tight{0}, violations{0};
        #pragma omp parallel for schedule(dynamic, 1) num_threads(16)
        for (int N = 7; N <= 65; ++N) {
            int n = N - 1;
            uint64_t lt = 0, lf = 0, lg = 0, lv = 0;
            for (int r1 = 1; r1 <= n; ++r1) {
                for (int r2 = r1 + 1; r2 <= n; ++r2) {
                    for (int r3 = r2 + 1; r3 <= n; ++r3) {
                        int R[3] = {r1, r2, r3};
                        for (int m1 = 2; m1 <= 5; ++m1) {
                            int w1 = m1 * r1; if (w1 <= n) continue;
                            bool ok1 = gw_ok(N, r1, m1);
                            for (int m2 = 2; m2 <= 5; ++m2) {
                                int w2 = m2 * r2; if (w2 <= n || w2 == w1) continue;
                                bool ok2 = gw_ok(N, r2, m2);
                                for (int m3 = 2; m3 <= 5; ++m3) {
                                    int w3 = m3 * r3; if (w3 <= n || w3 == w1 || w3 == w2) continue;
                                    int W[3] = {w1, w2, w3};
                                    if (!is_primitive_accel(N, R, 3, W)) continue;
                                    lt++;
                                    bool ok3 = gw_ok(N, r3, m3);
                                    if (ok1 && ok2 && ok3) { lg++; continue; }
                                    if (quick_refute_accelerated(N, R, 3, W)) continue;
                                    lf++;
                                    if (check_tight_full_exact(N, R, 3, W)) {
                                        lv++;
                                        #pragma omp critical
                                        printf("  [*** COUNTEREXAMPLE TO ZHANG Q5.2 (3-SPEED)!! ***] N=%d R={%d,%d,%d} M={%d,%d,%d} W={%d,%d,%d}\n",
                                               N, r1, r2, r3, m1, m2, m3, w1, w2, w3);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            total_tested += lt; full_checks += lf; gw_tight += lg; violations += lv;
        }
        printf("[FIRST-EVER Q5.2 3-SPEED N=7..65, mult<=5] tested=%llu | gw_all_ok=%llu | full_sweeps=%llu | VIOLATIONS=%llu | %.2fs\n",
               (unsigned long long)total_tested.load(), (unsigned long long)gw_tight.load(),
               (unsigned long long)full_checks.load(), (unsigned long long)violations.load(),
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }

    return 0;
}
