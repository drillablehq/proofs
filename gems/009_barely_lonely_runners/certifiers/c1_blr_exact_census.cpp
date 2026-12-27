// Hardware Probe (C6 + C10 + C22): Exact Zero-Float Bitset Hitting-Set + Disjoint-Packing
// + Exact Integer Open-Interval Sweep-Line Census for Barely Lonely Runners (ML(V) < 1/n)
//
// Targets (all 100% exact integer arithmetic, ZERO floats):
//   0. Mandatory Recall Gates:
//      - n = 7, H = 7..112: must recover 100% of E_7 (27 sporadic + 16 family = 43 primitive sets)
//      - n = 8, H = 8..80:  must recover 100% of E_8 (17 sporadic + 30 family = 47 primitive sets)
//   1. Target 1 (NEW FRONTIER): First-ever exhaustive census of n = 9 (ML(V) < 1/9, 10 runners!)
//      for H = 9, 10, 11, ... up to 260s deadline on 16 cores!
//   2. Target 2 (BEYOND DEC 2026 SOTA): Exhaustive n = 8 (ML(V) < 1/8) strictly beyond
//      arXiv:2610.40694v3's H = 256 ceiling (H = 257, 258, ...) up to 260s deadline on 16 cores!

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
#include <set>
#include <string>
#include <vector>
#include <omp.h>

static constexpr int MAXW = 10; // up to H = 639 (10 x 64 = 640 bits!)

struct Bits {
    uint64_t w[MAXW] = {};
    int nw = 0;

    inline void clear(int nwords) { nw = nwords; for (int i = 0; i < nw; ++i) w[i] = 0; }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline void clr(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline bool empty() const { uint64_t acc = 0; for (int i = 0; i < nw; ++i) acc |= w[i]; return acc == 0; }
    inline int popcount() const {
        int c = 0;
        for (int i = 0; i < nw; ++i) c += __builtin_popcountll(w[i]);
        return c;
    }
    inline int popcount_and(const Bits& o) const {
        int c = 0;
        for (int i = 0; i < nw; ++i) c += __builtin_popcountll(w[i] & o.w[i]);
        return c;
    }
    inline bool intersects(const Bits& o) const {
        for (int i = 0; i < nw; ++i) if (w[i] & o.w[i]) return true;
        return false;
    }
    inline void and_with(const Bits& o) {
        for (int i = 0; i < nw; ++i) w[i] &= o.w[i];
    }
    inline void or_with(const Bits& o) {
        for (int i = 0; i < nw; ++i) w[i] |= o.w[i];
    }
    inline bool operator==(const Bits& o) const {
        if (nw != o.nw) return false;
        for (int i = 0; i < nw; ++i) if (w[i] != o.w[i]) return false;
        return true;
    }
    inline bool is_superset_of(const Bits& sub) const {
        for (int i = 0; i < nw; ++i) if ((sub.w[i] & ~w[i]) != 0) return false;
        return true;
    }
};

// Exact integer rational a/b with b > 0
struct Rat {
    int64_t num, den;
    inline bool operator<(const Rat& o) const { return num * o.den < o.num * den; }
    inline bool operator>(const Rat& o) const { return num * o.den > o.num * den; }
};

// 100% ZERO-FLOAT exact test: is ML(V) < 1/n?
// True iff the union of OPEN intervals ((n*k - 1)/(n*v), (n*k + 1)/(n*v)) covers the CLOSED interval [0, 1/2]!
static bool check_ml_strictly_less_than_inv_n(const int* V, int n) {
    // Max intervals across V: roughly sum(V)/2 + n. For n=9, H=500 -> <= 2300 intervals!
    struct Iv { Rat lo, hi; };
    thread_local std::vector<Iv> ivs;
    ivs.clear();
    for (int i = 0; i < n; ++i) {
        int64_t v = V[i];
        int64_t nv = (int64_t)n * v;
        int64_t kmax = (v / 2) + 1;
        // k = 0 covers (-1/(nv), +1/(nv)) -> covers 0 strictly!
        ivs.push_back({{-1, nv}, {1, nv}});
        for (int64_t k = 1; k <= kmax; ++k) {
            int64_t lo_n = (int64_t)n * k - 1;
            int64_t hi_n = (int64_t)n * k + 1;
            if (2 * lo_n > nv) break; // lo > 1/2
            ivs.push_back({{lo_n, nv}, {hi_n, nv}});
        }
    }
    std::sort(ivs.begin(), ivs.end(), [](const Iv& a, const Iv& b) {
        int64_t lhs = a.lo.num * b.lo.den, rhs = b.lo.num * a.lo.den;
        if (lhs != rhs) return lhs < rhs;
        return a.hi.num * b.hi.den > b.hi.num * a.hi.den;
    });
    // Start at cur_end = 0 (strictly covered by k=0 which has lo < 0 and hi > 0!)
    Rat cur_end = {0, 1};
    bool started = false;
    for (const auto& iv : ivs) {
        if (!started) {
            // Must strictly cover 0: iv.lo < 0
            if (iv.lo.num >= 0) return false;
            cur_end = iv.hi;
            started = true;
        } else {
            // Must STRICTLY overlap cur_end (iv.lo < cur_end), because intervals are OPEN!
            if (!(iv.lo < cur_end)) return false;
            if (cur_end < iv.hi) cur_end = iv.hi;
        }
        // Check if cur_end > 1/2 strictly!
        if (2 * cur_end.num > cur_end.den) return true;
    }
    return (2 * cur_end.num > cur_end.den);
}

// Check if V is primitive (gcd == 1)
static inline bool is_primitive(const int* V, int n) {
    int g = V[0];
    for (int i = 1; i < n; ++i) {
        g = std::gcd(g, V[i]);
        if (g == 1) return true;
    }
    return g == 1;
}

// Build witness clauses for fixed (n, H) with v_n = H already selected (so keep ONLY clauses with H NOT in C!)
struct ClauseSet {
    int n, H, nw;
    std::vector<Bits> branch_clauses; // top compact clauses for fast MCV branching
    std::vector<Bits> filter_clauses; // larger set for rem==1 intersection & leaf filtering
    std::vector<std::vector<int>> speed_to_branch_clauses; // inverted index: speed -> branch clause ids containing it
};

static ClauseSet build_clauses_for_H(int n, int H, int Q_max, int max_branch = 256, int max_filter = 3072) {
    ClauseSet cs;
    cs.n = n; cs.H = H; cs.nw = (H + 64) / 64;
    assert(cs.nw <= MAXW);

    // Collect candidate witness times p/q in (0, 1/2] with gcd(p,q)=1 and H NOT covered by p/q:
    //   n * min(H*p % q, q - H*p % q) >= q
    std::vector<std::pair<int, int>> witnesses;
    // 1. All reduced Farey fractions with q <= Q_max
    for (int q = 2; q <= Q_max; ++q) {
        for (int p = 1; 2 * p <= q; ++p) {
            if (std::gcd(p, q) != 1) continue;
            int r = (H * p) % q;
            if (2 * r > q) r = q - r;
            if (n * r >= q) witnesses.push_back({p, q});
        }
    }
    // 2. Also add exact right-endpoints of H's own forbidden intervals: t = (n*k + 1) / (n*H) for 0 <= k <= H/2
    //    (At t = (n*k+1)/(n*H), ||H*t|| = 1/n, so H does NOT strictly cover t -> H is NEVER in C(t)!)
    for (int k = 0; 2 * k <= H; ++k) {
        int p = n * k + 1;
        int q = n * H;
        if (2 * p > q) continue;
        int g = std::gcd(p, q);
        p /= g; q /= g;
        if (q > Q_max) witnesses.push_back({p, q});
    }

    // Build bitset clauses
    std::vector<std::pair<int, Bits>> raw;
    raw.reserve(witnesses.size());
    for (auto [p, q] : witnesses) {
        Bits b; b.clear(cs.nw);
        for (int a = 1; a < H; ++a) {
            int r = (int)(((int64_t)a * p) % q);
            if (2 * r > q) r = q - r;
            if ((int64_t)n * r < q) b.set(a);
        }
        int pc = b.popcount();
        if (pc == 0) {
            // Empty clause unsatisfied by H -> IMPOSSIBLE for any tuple with max=H!
            cs.branch_clauses.push_back(b);
            return cs;
        }
        raw.push_back({pc, b});
    }

    // Sort by increasing popcount (tightest clauses first!) and deduplicate + prune supersets among top clauses
    std::sort(raw.begin(), raw.end(), [](const auto& a, const auto& b) {
        if (a.first != b.first) return a.first < b.first;
        for (int i = 0; i < a.second.nw; ++i)
            if (a.second.w[i] != b.second.w[i]) return a.second.w[i] < b.second.w[i];
        return false;
    });

    std::vector<Bits> unique_c;
    unique_c.reserve(raw.size());
    for (const auto& [pc, b] : raw) {
        if (!unique_c.empty() && unique_c.back() == b) continue;
        // Check if any already-kept smaller clause (among first 512) is a subset of b
        bool subsumed = false;
        int chk_lim = std::min<int>((int)unique_c.size(), 512);
        for (int i = 0; i < chk_lim; ++i) {
            if (b.is_superset_of(unique_c[i])) { subsumed = true; break; }
        }
        if (!subsumed) {
            unique_c.push_back(b);
            if ((int)unique_c.size() >= max_filter) break;
        }
    }

    int nb = std::min<int>((int)unique_c.size(), max_branch);
    cs.branch_clauses.assign(unique_c.begin(), unique_c.begin() + nb);
    cs.filter_clauses = std::move(unique_c);
    cs.speed_to_branch_clauses.assign(H + 1, {});
    for (int ci = 0; ci < nb; ++ci) {
        for (int a = 1; a < H; ++a)
            if (cs.branch_clauses[ci].test(a)) cs.speed_to_branch_clauses[a].push_back(ci);
    }
    return cs;
}

struct SolverCtx {
    const ClauseSet* cs = nullptr;
    int n = 0, H = 0;
    int chosen[16] = {};
    uint64_t nodes = 0;
    uint64_t leaves_checked = 0;
    std::vector<std::vector<int>> hits;

    // Recursive exact hitting-set solver:
    // depth = # speeds chosen so far (chosen[0] = H already placed at depth=1)
    // unsat_mask[4] = bitmask of which branch_clauses (up to 256) are still UNSATISFIED!
    void dfs(int depth, Bits avail, uint64_t unsat[4]) {
        nodes++;
        int rem = n - depth;
        int nb = (int)cs->branch_clauses.size();

        if (rem == 0) {
            // Check remaining branch clauses first (fast!)
            if ((unsat[0] | unsat[1] | unsat[2] | unsat[3]) != 0) return;
            // Check all filter clauses!
            Bits sel; sel.clear(cs->nw);
            for (int i = 0; i < n; ++i) sel.set(chosen[i]);
            for (size_t ci = nb; ci < cs->filter_clauses.size(); ++ci) {
                if (!sel.intersects(cs->filter_clauses[ci])) return;
            }
            if (!is_primitive(chosen, n)) return;
            leaves_checked++;
            if (check_ml_strictly_less_than_inv_n(chosen, n)) {
                std::vector<int> v(chosen, chosen + n);
                std::sort(v.begin(), v.end());
                hits.push_back(std::move(v));
            }
            return;
        }

        if (rem == 1) {
            // Intersect `avail` with EVERY unsatisfied branch clause first!
            for (int blk = 0; blk < 4; ++blk) {
                uint64_t m = unsat[blk];
                while (m) {
                    int bit = __builtin_ctzll(m); m &= m - 1;
                    int ci = blk * 64 + bit;
                    avail.and_with(cs->branch_clauses[ci]);
                    if (avail.empty()) return;
                }
            }
            // Intersect `avail` with every filter clause not already hit by chosen[0..depth-1]!
            Bits sel; sel.clear(cs->nw);
            for (int i = 0; i < depth; ++i) sel.set(chosen[i]);
            for (size_t ci = nb; ci < cs->filter_clauses.size(); ++ci) {
                if (!sel.intersects(cs->filter_clauses[ci])) {
                    avail.and_with(cs->filter_clauses[ci]);
                    if (avail.empty()) return;
                }
            }
            // Test every remaining candidate speed in avail!
            for (int w = 0; w < avail.nw; ++w) {
                uint64_t bits = avail.w[w];
                while (bits) {
                    int b = __builtin_ctzll(bits); bits &= bits - 1;
                    int a = (w << 6) + b;
                    chosen[depth] = a;
                    if (!is_primitive(chosen, n)) continue;
                    leaves_checked++;
                    if (check_ml_strictly_less_than_inv_n(chosen, n)) {
                        std::vector<int> v(chosen, chosen + n);
                        std::sort(v.begin(), v.end());
                        hits.push_back(std::move(v));
                    }
                }
            }
            return;
        }

        // Find minimum-cardinality unsatisfied branch clause (MCV / MRV)
        int best_ci = -1;
        int best_cnt = 1000000;
        for (int blk = 0; blk < 4; ++blk) {
            uint64_t m = unsat[blk];
            while (m) {
                int bit = __builtin_ctzll(m); m &= m - 1;
                int ci = blk * 64 + bit;
                int cnt = cs->branch_clauses[ci].popcount_and(avail);
                if (cnt == 0) return; // Instant conflict!
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_ci = ci;
                    if (cnt == 1) goto found_mcv; // Unit propagation!
                }
            }
        }
    found_mcv:
        // Disjoint-clause packing lower bound (C6 + C10): if rem <= 4 and best_cnt >= 2, check if > rem disjoint unsat clauses exist!
        if (best_ci >= 0 && best_cnt >= 2 && rem <= 4) {
            Bits used; used.clear(cs->nw);
            int packed = 0;
            // Start with best_ci
            Bits cur = cs->branch_clauses[best_ci]; cur.and_with(avail);
            used.or_with(cur); packed = 1;
            for (int blk = 0; blk < 4 && packed <= rem; ++blk) {
                uint64_t m = unsat[blk];
                while (m && packed <= rem) {
                    int bit = __builtin_ctzll(m); m &= m - 1;
                    int ci = blk * 64 + bit;
                    if (ci == best_ci) continue;
                    Bits c_av = cs->branch_clauses[ci]; c_av.and_with(avail);
                    if (!c_av.intersects(used)) {
                        used.or_with(c_av);
                        packed++;
                        if (packed > rem) return; // PROVED IMPOSSIBLE!
                    }
                }
            }
        }

        // Choose branching bitset: either best_ci & avail, or all of avail if all branch_clauses are satisfied
        Bits cand;
        if (best_ci >= 0) {
            cand = cs->branch_clauses[best_ci];
            cand.and_with(avail);
        } else {
            // Also check if any filter clause is unsatisfied before branching on all of avail!
            Bits sel; sel.clear(cs->nw);
            for (int i = 0; i < depth; ++i) sel.set(chosen[i]);
            int best_f = -1, best_fc = 1000000;
            for (size_t ci = nb; ci < cs->filter_clauses.size(); ++ci) {
                if (!sel.intersects(cs->filter_clauses[ci])) {
                    int c = cs->filter_clauses[ci].popcount_and(avail);
                    if (c == 0) return;
                    if (c < best_fc) { best_fc = c; best_f = (int)ci; if (c == 1) break; }
                }
            }
            if (best_f >= 0) {
                cand = cs->filter_clauses[best_f];
                cand.and_with(avail);
            } else {
                cand = avail;
            }
        }

        // Branch over every speed a in `cand`, removing `a` from `avail` for subsequent siblings (disjoint partition!)
        Bits next_avail = avail;
        for (int w = 0; w < cand.nw; ++w) {
            uint64_t bits = cand.w[w];
            while (bits) {
                int b = __builtin_ctzll(bits); bits &= bits - 1;
                int a = (w << 6) + b;
                next_avail.clr(a);
                if (next_avail.popcount() < rem - 1) return; // Not enough speeds left!

                uint64_t next_unsat[4] = {unsat[0], unsat[1], unsat[2], unsat[3]};
                for (int ci : cs->speed_to_branch_clauses[a]) {
                    next_unsat[ci >> 6] &= ~(1ULL << (ci & 63));
                }
                chosen[depth] = a;
                dfs(depth + 1, next_avail, next_unsat);
            }
        }
    }
};

// Solve a single height H for given n using 16-core OpenMP parallelism over root branches!
static std::vector<std::vector<int>> solve_height(int n, int H, int Q_max, uint64_t& out_nodes, uint64_t& out_leaves) {
    ClauseSet cs = build_clauses_for_H(n, H, Q_max, 256, 3072);
    if (!cs.branch_clauses.empty() && cs.branch_clauses[0].empty()) {
        out_nodes = 1; out_leaves = 0;
        return {};
    }
    int nb = (int)cs.branch_clauses.size();
    uint64_t init_unsat[4] = {0, 0, 0, 0};
    for (int ci = 0; ci < nb; ++ci) init_unsat[ci >> 6] |= (1ULL << (ci & 63));

    Bits avail; avail.clear(cs.nw);
    for (int a = 1; a < H; ++a) avail.set(a);

    // Pick root MCV clause to split tasks across 16 OpenMP threads!
    int root_ci = 0; // already sorted by popcount!
    Bits root_cand = (nb > 0) ? cs.branch_clauses[root_ci] : avail;
    root_cand.and_with(avail);

    std::vector<int> root_speeds;
    for (int a = 1; a < H; ++a) if (root_cand.test(a)) root_speeds.push_back(a);

    // Precompute exact disjoint avail bitset for each root child
    struct RootTask { int a; Bits av; uint64_t unsat[4]; };
    std::vector<RootTask> tasks;
    Bits cur_av = avail;
    for (int a : root_speeds) {
        cur_av.clr(a);
        if (cur_av.popcount() < n - 2) break;
        RootTask rt; rt.a = a; rt.av = cur_av;
        for (int k = 0; k < 4; ++k) rt.unsat[k] = init_unsat[k];
        for (int ci : cs.speed_to_branch_clauses[a]) rt.unsat[ci >> 6] &= ~(1ULL << (ci & 63));
        tasks.push_back(std::move(rt));
    }

    std::vector<std::vector<int>> all_hits;
    uint64_t tot_nodes = 0, tot_leaves = 0;

    #pragma omp parallel num_threads(16)
    {
        SolverCtx ctx;
        ctx.cs = &cs; ctx.n = n; ctx.H = H;
        ctx.chosen[0] = H;

        #pragma omp for schedule(dynamic, 1)
        for (size_t ti = 0; ti < tasks.size(); ++ti) {
            ctx.chosen[1] = tasks[ti].a;
            uint64_t u[4] = {tasks[ti].unsat[0], tasks[ti].unsat[1], tasks[ti].unsat[2], tasks[ti].unsat[3]};
            ctx.dfs(2, tasks[ti].av, u);
        }

        #pragma omp critical
        {
            tot_nodes += ctx.nodes;
            tot_leaves += ctx.leaves_checked;
            for (auto& h : ctx.hits) all_hits.push_back(std::move(h));
        }
    }
    std::sort(all_hits.begin(), all_hits.end());
    all_hits.erase(std::unique(all_hits.begin(), all_hits.end()), all_hits.end());
    out_nodes = tot_nodes;
    out_leaves = tot_leaves;
    return all_hits;
}

static bool is_n7_family(const std::vector<int>& v) {
    // {1,2,3,4,5,6, 7s}
    return v.size() == 7 && v[0]==1 && v[1]==2 && v[2]==3 && v[3]==4 && v[4]==5 && v[5]==6 && (v[6] % 7 == 0);
}
static bool is_n8_family(const std::vector<int>& v) {
    if (v.size() != 8) return false;
    static const std::vector<int> U1 = {1,2,3,4,5,6,7};
    static const std::vector<int> U2 = {1,2,3,4,5,7,12};
    static const std::vector<int> U3 = {1,4,5,6,7,11,13};
    for (const auto& U : {U1, U2, U3}) {
        // Check if removing one multiple of 8 leaves U
        for (int idx = 0; idx < 8; ++idx) {
            if (v[idx] % 8 != 0) continue;
            std::vector<int> rem;
            for (int j = 0; j < 8; ++j) if (j != idx) rem.push_back(v[j]);
            if (rem == U) return true;
        }
    }
    return false;
}
static bool is_n9_trivial_family(const std::vector<int>& v) {
    // {1,2,3,4,5,6,7,8, 9s}
    if (v.size() != 9) return false;
    static const std::vector<int> B8 = {1,2,3,4,5,6,7,8};
    for (int idx = 0; idx < 9; ++idx) {
        if (v[idx] % 9 != 0) continue;
        std::vector<int> rem;
        for (int j = 0; j < 9; ++j) if (j != idx) rem.push_back(v[j]);
        if (rem == B8) return true;
    }
    return false;
}

static void dump_hits_json(const std::string& path, int n, int H_lo, int H_hi, const std::vector<std::vector<int>>& hits) {
    std::ofstream out(path);
    out << "{\n  \"n\": " << n << ",\n  \"H_lo\": " << H_lo << ",\n  \"H_hi\": " << H_hi << ",\n  \"count\": " << hits.size() << ",\n  \"sets\": [\n";
    for (size_t i = 0; i < hits.size(); ++i) {
        out << "    [";
        for (size_t j = 0; j < hits[i].size(); ++j) { if (j) out << ", "; out << hits[i][j]; }
        out << "]" << (i + 1 < hits.size() ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
}

int main(int argc, char** argv) {
    std::string out_dir = (argc > 1) ? argv[1] : "/tmp/blr_c1_out";
    double budget_n9 = (argc > 2) ? std::atof(argv[2]) : 250.0;
    double budget_n8 = (argc > 3) ? std::atof(argv[3]) : 250.0;

    printf("=== BARELY LONELY RUNNERS (C6+C10+C22): ZERO-FLOAT BITSET HITTING-SET + PACKING CENSUS (16 CORES) ===\n");

    // 0A. MANDATORY RECALL GATE 1: n=7, H=7..112 -> must recover ALL 27 E_7 sporadic + 16 family = 43 primitive!
    {
        auto t0 = std::chrono::steady_clock::now();
        int fam = 0, spor = 0; uint64_t tn = 0, tl = 0;
        for (int H = 7; H <= 112; ++H) {
            uint64_t nd = 0, lv = 0;
            auto hs = solve_height(7, H, 100, nd, lv);
            tn += nd; tl += lv;
            for (const auto& v : hs) { if (is_n7_family(v)) fam++; else spor++; }
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("[RECALL-GATE n=7, H<=112] family=%d (exp 16), sporadic_E7=%d (exp 27) | nodes=%llu, leaves=%llu | %.2fs\n",
               fam, spor, (unsigned long long)tn, (unsigned long long)tl, dt);
        fflush(stdout);
        assert(fam == 16 && spor == 27);
    }

    // 0B. MANDATORY RECALL GATE 2: n=8, H=8..80 -> must recover ALL 17 E_8 sporadic + 30 U_i U {8s} = 47 primitive!
    {
        auto t0 = std::chrono::steady_clock::now();
        int fam = 0, spor = 0; uint64_t tn = 0, tl = 0;
        for (int H = 8; H <= 80; ++H) {
            uint64_t nd = 0, lv = 0;
            auto hs = solve_height(8, H, 110, nd, lv);
            tn += nd; tl += lv;
            for (const auto& v : hs) { if (is_n8_family(v)) fam++; else spor++; }
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("[RECALL-GATE n=8, H<=80 ] family=%d (exp 30), sporadic_E8=%d (exp 17) | nodes=%llu, leaves=%llu | %.2fs\n",
               fam, spor, (unsigned long long)tn, (unsigned long long)tl, dt);
        fflush(stdout);
        assert(fam == 30 && spor == 17);
    }

    // 1. TARGET 1: FIRST-EVER EXHAUSTIVE CENSUS OF n = 9 (ML(V) < 1/9, 10 RUNNERS!)
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::vector<int>> all_n9, spor_n9;
        int last_H = 8;
        uint64_t tn = 0, tl = 0;
        printf("\n=== TARGET 1: FIRST-EVER EXHAUSTIVE CENSUS OF n = 9 (ML < 1/9, budget=%.0fs) ===\n", budget_n9);
        for (int H = 9; H <= 600; ++H) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el >= budget_n9) break;
            uint64_t nd = 0, lv = 0;
            int qm = std::min(160, std::max(90, H));
            auto hs = solve_height(9, H, qm, nd, lv);
            tn += nd; tl += lv;
            last_H = H;
            for (const auto& v : hs) {
                all_n9.push_back(v);
                if (!is_n9_trivial_family(v)) {
                    spor_n9.push_back(v);
                    printf("  [*** NEW n=9 SPORADIC (E_9)!! ***] H=%3d: [", H);
                    for (int i = 0; i < 9; ++i) printf("%d%s", v[i], i < 8 ? ", " : "");
                    printf("]\n");
                    fflush(stdout);
                }
            }
            if (H % 16 == 0 || H <= 20) {
                double el2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                printf("  [n=9 progress] certified H<=%3d | total=%zu, non_trivial_E9=%zu | nodes=%llu | %.1fs\n",
                       H, all_n9.size(), spor_n9.size(), (unsigned long long)tn, el2);
                fflush(stdout);
            }
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        dump_hits_json(out_dir + "/n9_exhaustive_hits.json", 9, 9, last_H, all_n9);
        printf("[TARGET-1 DONE] n=9 EXHAUSTIVELY CERTIFIED H=9..%d | total=%zu | non_trivial_E9=%zu | nodes=%llu | leaves=%llu | %.1fs\n",
               last_H, all_n9.size(), spor_n9.size(), (unsigned long long)tn, (unsigned long long)tl, dt);
        fflush(stdout);
    }

    // 2. TARGET 2: PUSHING n = 8 (ML(V) < 1/8) STRICTLY BEYOND arXiv:2610.40694v3's H = 256 CEILING!
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::vector<int>> all_n8, spor_n8;
        int last_H = 256;
        uint64_t tn = 0, tl = 0;
        printf("\n=== TARGET 2: EXHAUSTIVE n = 8 PUSH STRICTLY BEYOND H = 256 (budget=%.0fs) ===\n", budget_n8);
        for (int H = 257; H <= 630; ++H) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el >= budget_n8) break;
            uint64_t nd = 0, lv = 0;
            auto hs = solve_height(8, H, 160, nd, lv);
            tn += nd; tl += lv;
            last_H = H;
            for (const auto& v : hs) {
                all_n8.push_back(v);
                if (!is_n8_family(v)) {
                    spor_n8.push_back(v);
                    printf("  [*** BRAND-NEW n=8 SPORADIC (H>256)!! ***] H=%3d: [", H);
                    for (int i = 0; i < 8; ++i) printf("%d%s", v[i], i < 7 ? ", " : "");
                    printf("]\n");
                    fflush(stdout);
                }
            }
            if ((H - 256) % 10 == 0 || H <= 262) {
                double el2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                printf("  [n=8 progress] certified H=257..%3d | fam=%zu, NEW_spor=%zu | nodes=%llu | %.1fs\n",
                       H, all_n8.size() - spor_n8.size(), spor_n8.size(), (unsigned long long)tn, el2);
                fflush(stdout);
            }
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        dump_hits_json(out_dir + "/n8_gt256_hits.json", 8, 257, last_H, all_n8);
        printf("[TARGET-2 DONE] n=8 EXHAUSTIVELY CERTIFIED H=257..%d | fam=%zu | NEW_spor=%zu | nodes=%llu | leaves=%llu | %.1fs\n",
               last_H, all_n8.size() - spor_n8.size(), spor_n8.size(), (unsigned long long)tn, (unsigned long long)tl, dt);
        fflush(stdout);
    }

    return 0;
}
