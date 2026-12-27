// Deep Zhang (arXiv:2608.13599) Q5.3 Exact Tight-Set Hunt (2-, 3-, 4-, FIRST-EVER 5-Speed!)
// Plus FIRST-EVER Exhaustive 3-Speed Non-Multiple Barely-Lonely (ML < 1/n) Family Scan (checking E_14 #4 generalizations!)
//
// Zero-float exact integer arithmetic (signed __int128 cross-products, 640-bit B10 candidate masks):
//   1. Deep 2-speed tight (ML = 1/(n+1)): n = 7..42, ALL pairs,   w <= 14*n (3.5x Zhang's 4n bound; max ncand=546 <= 640)
//   2. Deep 3-speed tight (ML = 1/(n+1)): n = 7..28, ALL triples, w <= 10*n (max ncand=252 <= 640)
//   3. Deep 4-speed tight (ML = 1/(n+1)): n = 7..18, ALL 4-tuples, w <= 6*n (max ncand=90  <= 640)
//   4. FIRST-EVER 5-speed tight (ML = 1/(n+1)): n = 7..14, ALL 5-tuples, w <= 4*n (max ncand=42 <= 640)
//   5. FIRST-EVER 3-speed non-multiple BLR (ML < 1/n) scan: n = 8..18, ALL triples, w <= 4*n (max ncand=54 <= 640)

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>
#include <omp.h>

struct Rat {
    int64_t num, den; // den > 0
    inline bool operator<(const Rat& o) const { return (__int128)num * o.den < (__int128)o.num * den; }
    inline bool operator<=(const Rat& o) const { return (__int128)num * o.den <= (__int128)o.num * den; }
};
struct Iv { Rat lo, hi; };

static inline Rat reduce_rat(int64_t a, int64_t b) {
    if (b < 0) { a = -a; b = -b; }
    int64_t g = std::gcd(a < 0 ? -a : a, b);
    return {a / g, b / g};
}

static std::vector<Iv> compute_uncovered_arcs(const std::vector<int>& retained, int N_den, bool strict_bl) {
    std::vector<Iv> bad;
    bad.reserve(retained.size() * 16);
    for (int v : retained) {
        int64_t nv = (int64_t)N_den * v;
        int64_t kmax = (v / 2) + 1;
        bad.push_back({{-1, nv}, {1, nv}});
        for (int64_t k = 1; k <= kmax; ++k) {
            int64_t lo = (int64_t)N_den * k - 1;
            int64_t hi = (int64_t)N_den * k + 1;
            if (2 * lo > nv) break;
            bad.push_back({{lo, nv}, {hi, nv}});
        }
    }
    std::sort(bad.begin(), bad.end(), [](const Iv& a, const Iv& b) {
        __int128 l = (__int128)a.lo.num * b.lo.den, r = (__int128)b.lo.num * a.lo.den;
        if (l != r) return l < r;
        return (__int128)a.hi.num * b.hi.den > (__int128)b.hi.num * a.hi.den;
    });

    std::vector<Iv> gaps;
    Rat cur = {0, 1}, half = {1, 2};
    bool started = false;
    for (const auto& iv : bad) {
        if (!started) { cur = iv.hi; started = true; continue; }
        bool is_gap = strict_bl ? (cur <= iv.lo) : (cur < iv.lo);
        if (is_gap) {
            Rat hi_g = (half < iv.lo) ? half : iv.lo;
            if (strict_bl ? (cur <= hi_g) : (cur < hi_g)) gaps.push_back({cur, hi_g});
            cur = iv.hi;
        } else if (cur < iv.hi) {
            cur = iv.hi;
        }
        if (strict_bl ? (half < cur) : (half <= cur)) break;
    }
    if (strict_bl ? (cur <= half) : (cur < half)) gaps.push_back({cur, half});
    return gaps;
}

static bool check_W_covers_gaps_exact(const std::vector<Iv>& gaps, const int* W, int kW, int N_den, bool strict_bl) {
    thread_local std::vector<Iv> ivs;
    for (const auto& g : gaps) {
        ivs.clear();
        for (int wi = 0; wi < kW; ++wi) {
            int64_t w = W[wi], nw = (int64_t)N_den * w;
            int64_t m_lo = (int64_t)(((__int128)w * g.lo.num) / g.lo.den) - 1;
            int64_t m_hi = (int64_t)(((__int128)w * g.hi.num) / g.hi.den) + 2;
            if (m_lo < 0) m_lo = 0;
            for (int64_t m = m_lo; m <= m_hi; ++m) {
                Rat lo = {m * N_den - 1, nw}, hi = {m * N_den + 1, nw};
                if (strict_bl ? (hi <= g.lo) : (hi < g.lo)) continue;
                if (strict_bl ? (g.hi <= lo) : (g.hi < lo)) break;
                ivs.push_back({lo, hi});
            }
        }
        if (ivs.empty()) return false;
        std::sort(ivs.begin(), ivs.end(), [](const Iv& a, const Iv& b) {
            __int128 l = (__int128)a.lo.num * b.lo.den, r = (__int128)b.lo.num * a.lo.den;
            if (l != r) return l < r;
            return (__int128)a.hi.num * b.hi.den > (__int128)b.hi.num * a.hi.den;
        });
        Rat cur = g.lo;
        bool first = true;
        for (const auto& iv : ivs) {
            if (first) {
                if (strict_bl ? !(iv.lo < cur) : (cur < iv.lo)) return false;
                cur = iv.hi; first = false;
            } else {
                if (strict_bl ? !(iv.lo < cur) : (cur < iv.lo)) return false;
                if (cur < iv.hi) cur = iv.hi;
            }
            if (strict_bl ? (g.hi < cur) : (g.hi <= cur)) break;
        }
        if (strict_bl ? !(g.hi < cur) : (cur < g.hi)) return false;
    }
    return true;
}

static bool is_accelerated_baseline(const std::vector<int>& R, const std::vector<int>& W) {
    int k = (int)R.size();
    std::vector<int> perm(k);
    std::iota(perm.begin(), perm.end(), 0);
    do {
        bool ok = true;
        for (int i = 0; i < k; ++i) if (W[perm[i]] % R[i] != 0) { ok = false; break; }
        if (ok) return true;
    } while (std::next_permutation(perm.begin(), perm.end()));
    return false;
}

static bool is_primitive_vec(const std::vector<int>& retained, const int* W, int kW) {
    int g = retained.empty() ? W[0] : retained[0];
    for (int v : retained) { g = std::gcd(g, v); if (g == 1) return true; }
    for (int i = 0; i < kW; ++i) { g = std::gcd(g, W[i]); if (g == 1) return true; }
    return g == 1;
}

// 640-bit candidate mask (10 x uint64_t -> supports W_max - n <= 640 with ZERO truncation!)
struct B10 {
    uint64_t w[10] = {};
    int nw = 0;
    inline void clear(int nwords) { nw = nwords; for (int i = 0; i < nw; ++i) w[i] = 0; }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline void clr(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline bool empty() const { uint64_t a = 0; for (int i = 0; i < nw; ++i) a |= w[i]; return a == 0; }
    inline int popcount() const { int c = 0; for (int i = 0; i < nw; ++i) c += __builtin_popcountll(w[i]); return c; }
    inline int popcount_and(const B10& o) const { int c = 0; for (int i = 0; i < nw; ++i) c += __builtin_popcountll(w[i] & o.w[i]); return c; }
    inline bool intersects(const B10& o) const { for (int i = 0; i < nw; ++i) if (w[i] & o.w[i]) return true; return false; }
    inline void and_with(const B10& o) { for (int i = 0; i < nw; ++i) w[i] &= o.w[i]; }
    inline void or_with(const B10& o) { for (int i = 0; i < nw; ++i) w[i] |= o.w[i]; }
    inline bool operator==(const B10& o) const {
        if (nw != o.nw) return false;
        for (int i = 0; i < nw; ++i) if (w[i] != o.w[i]) return false;
        return true;
    }
};

struct ModHit {
    int n;
    std::vector<int> R, W;
    bool is_accel;
};

struct ModSolver {
    int n, N_den, k, ncand, nw;
    bool strict_bl;
    const std::vector<int>* retained;
    const std::vector<int>* R;
    const std::vector<Iv>* gaps;
    std::vector<B10> clauses;
    int chosen[8] = {};
    uint64_t checked = 0;
    std::vector<ModHit>* out;

    void dfs(int depth, B10 avail, const std::vector<int>& unsat) {
        int rem = k - depth;
        if (rem == 1) {
            for (int ci : unsat) {
                avail.and_with(clauses[ci]);
                if (avail.empty()) return;
            }
            for (int wd = 0; wd < nw; ++wd) {
                uint64_t m = avail.w[wd];
                while (m) {
                    int b = __builtin_ctzll(m); m &= m - 1;
                    chosen[depth] = n + 1 + (wd << 6) + b;
                    int W[8];
                    for (int i = 0; i < k; ++i) W[i] = chosen[i];
                    std::sort(W, W + k);
                    if (!is_primitive_vec(*retained, W, k)) continue;
                    checked++;
                    if (check_W_covers_gaps_exact(*gaps, W, k, N_den, strict_bl)) {
                        std::vector<int> Wv(W, W + k);
                        out->push_back({n, *R, Wv, is_accelerated_baseline(*R, Wv)});
                    }
                }
            }
            return;
        }
        int best_ci = -1, best_cnt = 1000000;
        for (int ci : unsat) {
            int c = clauses[ci].popcount_and(avail);
            if (c == 0) return;
            if (c < best_cnt) { best_cnt = c; best_ci = ci; if (c == 1) break; }
        }
        if (best_ci >= 0 && best_cnt >= 2) {
            B10 used = clauses[best_ci]; used.and_with(avail);
            int packed = 1;
            for (int ci : unsat) {
                if (ci == best_ci) continue;
                B10 ca = clauses[ci]; ca.and_with(avail);
                if (!ca.intersects(used)) { used.or_with(ca); if (++packed > rem) return; }
            }
        }
        B10 cand = (best_ci >= 0) ? clauses[best_ci] : avail;
        cand.and_with(avail);
        B10 next_av = avail;
        std::vector<int> next_unsat;
        next_unsat.reserve(unsat.size());

        for (int wd = 0; wd < nw; ++wd) {
            uint64_t m = cand.w[wd];
            while (m) {
                int b = __builtin_ctzll(m); m &= m - 1;
                int idx = (wd << 6) + b;
                next_av.clr(idx);
                if (next_av.popcount() < rem - 1) return;
                next_unsat.clear();
                for (int ci : unsat) if (!clauses[ci].test(idx)) next_unsat.push_back(ci);
                chosen[depth] = n + 1 + idx;
                dfs(depth + 1, next_av, next_unsat);
            }
        }
    }
};

static void solve_mod_general(int n, const std::vector<int>& R, int W_max, bool strict_bl,
                              std::vector<ModHit>& out_hits, uint64_t& out_checked) {
    int N_den = strict_bl ? n : (n + 1);
    int k = (int)R.size();
    std::vector<int> retained;
    retained.reserve(n - k);
    for (int v = 1; v <= n; ++v)
        if (std::find(R.begin(), R.end(), v) == R.end()) retained.push_back(v);

    auto gaps = compute_uncovered_arcs(retained, N_den, strict_bl);
    if (gaps.empty()) return;

    int ncand = W_max - n;
    assert(ncand <= 640);
    if (ncand < k) return;
    int nw = (ncand + 63) / 64;

    std::vector<Rat> witnesses;
    witnesses.reserve(gaps.size() * 6);
    for (const auto& g : gaps) {
        if (strict_bl && (__int128)g.lo.num * g.hi.den == (__int128)g.hi.num * g.lo.den) {
            witnesses.push_back(reduce_rat(g.lo.num, g.lo.den));
            continue;
        }
        __int128 a = g.lo.num, b = g.lo.den, c = g.hi.num, d = g.hi.den;
        __int128 bd = b * d, nlo = a * d, nhi = c * b;
        auto push_f = [&](__int128 num, __int128 den) {
            witnesses.push_back(reduce_rat((int64_t)num, (int64_t)den));
        };
        if (strict_bl) {
            witnesses.push_back(reduce_rat(g.lo.num, g.lo.den));
            witnesses.push_back(reduce_rat(g.hi.num, g.hi.den));
        }
        push_f(nlo + nhi, 2 * bd);
        push_f(3 * nlo + nhi, 4 * bd);
        push_f(nlo + 3 * nhi, 4 * bd);
        push_f(7 * nlo + nhi, 8 * bd);
        push_f(nlo + 7 * nhi, 8 * bd);
    }

    ModSolver s;
    s.n = n; s.N_den = N_den; s.k = k; s.ncand = ncand; s.nw = nw; s.strict_bl = strict_bl;
    s.retained = &retained; s.R = &R; s.gaps = &gaps; s.out = &out_hits;
    s.clauses.reserve(witnesses.size());

    for (const auto& t : witnesses) {
        B10 bm; bm.clear(nw);
        for (int idx = 0; idx < ncand; ++idx) {
            int64_t w = n + 1 + idx;
            int64_t rem = (int64_t)(((__int128)w * t.num) % t.den);
            if (2 * rem > t.den) rem = t.den - rem;
            bool ok = strict_bl ? ((__int128)N_den * rem < t.den) : ((__int128)N_den * rem <= t.den);
            if (ok) bm.set(idx);
        }
        if (bm.empty()) return;
        s.clauses.push_back(bm);
    }
    std::sort(s.clauses.begin(), s.clauses.end(), [](const B10& a, const B10& b) {
        int pa = a.popcount(), pb = b.popcount();
        if (pa != pb) return pa < pb;
        for (int i = 0; i < a.nw; ++i) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
        return false;
    });
    s.clauses.erase(std::unique(s.clauses.begin(), s.clauses.end()), s.clauses.end());

    B10 avail; avail.clear(nw);
    for (int idx = 0; idx < ncand; ++idx) avail.set(idx);
    std::vector<int> unsat(s.clauses.size());
    std::iota(unsat.begin(), unsat.end(), 0);
    s.dfs(0, avail, unsat);
    out_checked += s.checked;
}

int main(int argc, char** argv) {
    std::string out_dir = (argc > 1) ? argv[1] : "/tmp/blr_c5_out";
    std::vector<std::tuple<std::string, int, std::vector<int>, std::vector<int>>> json_hits;
    printf("=== DEEP ZHANG Q5.3 (2-, 3-, 4-, FIRST-EVER 5-SPEED TIGHT) + 3-SPEED BLR SCAN ===\n");

    // 1. DEEP 2-SPEED TIGHT: n = 7..42, w <= 14*n (3.5x Zhang's 4n bound!)
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::pair<int, std::vector<int>>> tasks;
        for (int n = 7; n <= 42; ++n)
            for (int r1 = 1; r1 <= n; ++r1)
                for (int r2 = r1 + 1; r2 <= n; ++r2)
                    tasks.push_back({n, {r1, r2}});
        std::vector<ModHit> all_h; uint64_t tc = 0;
        #pragma omp parallel num_threads(16)
        {
            std::vector<ModHit> lh; uint64_t lc = 0;
            #pragma omp for schedule(dynamic, 16)
            for (size_t i = 0; i < tasks.size(); ++i)
                solve_mod_general(tasks[i].first, tasks[i].second, 14 * tasks[i].first, false, lh, lc);
            #pragma omp critical
            { tc += lc; for (auto& h : lh) all_h.push_back(std::move(h)); }
        }
        int non_acc = 0, acc = 0; bool u3 = false;
        for (const auto& h : all_h) {
            if (h.is_accel) acc++;
            else {
                non_acc++;
                if (h.n == 7 && h.R == std::vector<int>{2, 3} && h.W == std::vector<int>{11, 13}) u3 = true;
                json_hits.push_back({"tight_2speed", h.n, h.R, h.W});
                printf("  [2-SPEED TIGHT NON-ACCEL] n=%2d drop={%d,%d} insert={%d,%d}\n", h.n, h.R[0], h.R[1], h.W[0], h.W[1]);
            }
        }
        printf("[DEEP 2-SPEED TIGHT n=7..42, w<=14n] tasks=%zu | leaves=%llu | accel=%d | NON_ACCEL=%d (U3=%d) | %.2fs\n",
               tasks.size(), (unsigned long long)tc, acc, non_acc, (int)u3,
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        assert(u3); fflush(stdout);
    }

    // 2. DEEP 3-SPEED TIGHT: n = 7..28, w <= 10*n!
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::pair<int, std::vector<int>>> tasks;
        for (int n = 7; n <= 28; ++n)
            for (int r1 = 1; r1 <= n; ++r1)
                for (int r2 = r1 + 1; r2 <= n; ++r2)
                    for (int r3 = r2 + 1; r3 <= n; ++r3)
                        tasks.push_back({n, {r1, r2, r3}});
        std::vector<ModHit> all_h; uint64_t tc = 0;
        #pragma omp parallel num_threads(16)
        {
            std::vector<ModHit> lh; uint64_t lc = 0;
            #pragma omp for schedule(dynamic, 32)
            for (size_t i = 0; i < tasks.size(); ++i)
                solve_mod_general(tasks[i].first, tasks[i].second, 10 * tasks[i].first, false, lh, lc);
            #pragma omp critical
            { tc += lc; for (auto& h : lh) all_h.push_back(std::move(h)); }
        }
        int non_acc = 0, acc = 0;
        for (const auto& h : all_h) {
            if (h.is_accel) acc++;
            else {
                non_acc++;
                json_hits.push_back({"tight_3speed", h.n, h.R, h.W});
                printf("  [*** BRAND-NEW 3-SPEED TIGHT NON-ACCEL!! ***] n=%2d drop={%d,%d,%d} insert={%d,%d,%d}\n",
                       h.n, h.R[0], h.R[1], h.R[2], h.W[0], h.W[1], h.W[2]);
            }
        }
        printf("[DEEP 3-SPEED TIGHT n=7..28, w<=10n] tasks=%zu | leaves=%llu | accel=%d | NON_ACCEL=%d | %.2fs\n",
               tasks.size(), (unsigned long long)tc, acc, non_acc,
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }

    // 3. DEEP 4-SPEED TIGHT: n = 7..18, w <= 6*n!
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::pair<int, std::vector<int>>> tasks;
        for (int n = 7; n <= 18; ++n)
            for (int r1 = 1; r1 <= n; ++r1)
                for (int r2 = r1 + 1; r2 <= n; ++r2)
                    for (int r3 = r2 + 1; r3 <= n; ++r3)
                        for (int r4 = r3 + 1; r4 <= n; ++r4)
                            tasks.push_back({n, {r1, r2, r3, r4}});
        std::vector<ModHit> all_h; uint64_t tc = 0;
        #pragma omp parallel num_threads(16)
        {
            std::vector<ModHit> lh; uint64_t lc = 0;
            #pragma omp for schedule(dynamic, 32)
            for (size_t i = 0; i < tasks.size(); ++i)
                solve_mod_general(tasks[i].first, tasks[i].second, 6 * tasks[i].first, false, lh, lc);
            #pragma omp critical
            { tc += lc; for (auto& h : lh) all_h.push_back(std::move(h)); }
        }
        int non_acc = 0, acc = 0;
        for (const auto& h : all_h) {
            if (h.is_accel) acc++;
            else {
                non_acc++;
                json_hits.push_back({"tight_4speed", h.n, h.R, h.W});
                printf("  [*** BRAND-NEW 4-SPEED TIGHT NON-ACCEL!! ***] n=%2d drop={%d,%d,%d,%d} insert={%d,%d,%d,%d}\n",
                       h.n, h.R[0], h.R[1], h.R[2], h.R[3], h.W[0], h.W[1], h.W[2], h.W[3]);
            }
        }
        printf("[DEEP 4-SPEED TIGHT n=7..18, w<=6n] tasks=%zu | leaves=%llu | accel=%d | NON_ACCEL=%d | %.2fs\n",
               tasks.size(), (unsigned long long)tc, acc, non_acc,
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }

    // 4. FIRST-EVER EXHAUSTIVE 5-SPEED TIGHT: n = 7..14, w <= 4*n!
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::pair<int, std::vector<int>>> tasks;
        for (int n = 7; n <= 14; ++n)
            for (int r1 = 1; r1 <= n; ++r1)
                for (int r2 = r1 + 1; r2 <= n; ++r2)
                    for (int r3 = r2 + 1; r3 <= n; ++r3)
                        for (int r4 = r3 + 1; r4 <= n; ++r4)
                            for (int r5 = r4 + 1; r5 <= n; ++r5)
                                tasks.push_back({n, {r1, r2, r3, r4, r5}});
        std::vector<ModHit> all_h; uint64_t tc = 0;
        #pragma omp parallel num_threads(16)
        {
            std::vector<ModHit> lh; uint64_t lc = 0;
            #pragma omp for schedule(dynamic, 16)
            for (size_t i = 0; i < tasks.size(); ++i)
                solve_mod_general(tasks[i].first, tasks[i].second, 4 * tasks[i].first, false, lh, lc);
            #pragma omp critical
            { tc += lc; for (auto& h : lh) all_h.push_back(std::move(h)); }
        }
        int non_acc = 0, acc = 0;
        for (const auto& h : all_h) {
            if (h.is_accel) acc++;
            else {
                non_acc++;
                json_hits.push_back({"tight_5speed", h.n, h.R, h.W});
                printf("  [*** BRAND-NEW 5-SPEED TIGHT NON-ACCEL!! ***] n=%2d drop={%d,%d,%d,%d,%d} insert={%d,%d,%d,%d,%d}\n",
                       h.n, h.R[0], h.R[1], h.R[2], h.R[3], h.R[4], h.W[0], h.W[1], h.W[2], h.W[3], h.W[4]);
            }
        }
        printf("[FIRST-EVER 5-SPEED TIGHT n=7..14, w<=4n] tasks=%zu | leaves=%llu | accel=%d | NON_ACCEL=%d | %.2fs\n",
               tasks.size(), (unsigned long long)tc, acc, non_acc,
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }

    // 5. FIRST-EVER 3-SPEED NON-MULTIPLE BARELY-LONELY (ML < 1/n) SCAN: n = 8..18, w <= 4*n!
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::pair<int, std::vector<int>>> tasks;
        for (int n = 8; n <= 18; ++n)
            for (int r1 = 1; r1 <= n; ++r1)
                for (int r2 = r1 + 1; r2 <= n; ++r2)
                    for (int r3 = r2 + 1; r3 <= n; ++r3)
                        tasks.push_back({n, {r1, r2, r3}});
        std::vector<ModHit> all_h; uint64_t tc = 0;
        #pragma omp parallel num_threads(16)
        {
            std::vector<ModHit> lh; uint64_t lc = 0;
            #pragma omp for schedule(dynamic, 16)
            for (size_t i = 0; i < tasks.size(); ++i)
                solve_mod_general(tasks[i].first, tasks[i].second, 4 * tasks[i].first, true, lh, lc);
            #pragma omp critical
            { tc += lc; for (auto& h : lh) all_h.push_back(std::move(h)); }
        }
        std::sort(all_h.begin(), all_h.end(), [](const ModHit& a, const ModHit& b) {
            if (a.n != b.n) return a.n < b.n;
            if (a.R != b.R) return a.R < b.R;
            return a.W < b.W;
        });
        int non_acc = 0;
        printf("\n=== NON-ACCELERATED 3-SPEED BARELY-LONELY (ML < 1/n) SETS FOR n = 8..18, w <= 4n ===\n");
        for (const auto& h : all_h) {
            if (!h.is_accel) {
                non_acc++;
                json_hits.push_back({"blr_3speed", h.n, h.R, h.W});
                printf("  [3-SPEED BLR NON-ACCEL] n=%2d | drop={%2d,%2d,%2d} insert={%2d,%2d,%2d}\n",
                       h.n, h.R[0], h.R[1], h.R[2], h.W[0], h.W[1], h.W[2]);
            }
        }
        printf("[3-SPEED BLR SCAN n=8..18, w<=4n] tasks=%zu | leaves=%llu | total=%zu | NON_ACCEL=%d | %.2fs\n",
               tasks.size(), (unsigned long long)tc, all_h.size(), non_acc,
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }

    {
        std::ofstream out(out_dir + "/q53_5speed_and_3speed_blr.json");
        out << "{\n  \"hits\": [\n";
        for (size_t i = 0; i < json_hits.size(); ++i) {
            const auto& [kind, n, R, W] = json_hits[i];
            std::vector<int> V;
            for (int v = 1; v <= n; ++v) if (std::find(R.begin(), R.end(), v) == R.end()) V.push_back(v);
            for (int w : W) V.push_back(w);
            std::sort(V.begin(), V.end());
            out << "    {\"kind\": \"" << kind << "\", \"n\": " << n << ", \"R\": [";
            for (size_t j = 0; j < R.size(); ++j) out << (j ? ", " : "") << R[j];
            out << "], \"W\": [";
            for (size_t j = 0; j < W.size(); ++j) out << (j ? ", " : "") << W[j];
            out << "], \"V\": [";
            for (size_t j = 0; j < V.size(); ++j) out << (j ? ", " : "") << V[j];
            out << "]}" << (i + 1 < json_hits.size() ? "," : "") << "\n";
        }
        out << "  ]\n}\n";
    }
    return 0;
}
