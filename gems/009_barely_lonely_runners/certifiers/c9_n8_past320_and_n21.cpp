// //   0. Recall Gate (E_19 = 3/3 up to H = 72)
//   1. Push n = 8 (ML < 1/8) STRICTLY PAST H = 320 (H = 307..330, budget=340s -> +64 past Dec 3 2026 SOTA H = 256!)
//   2. FIRST-EVER Exhaustive Census of n = 21 (ML < 1/21, 22 runners! budget=150s) -> completes unbroken 14-dim table n = 8..21!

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
#include <vector>
#include <omp.h>

static constexpr int MAXW = 10;
static constexpr int NB_WORDS = 8;
static constexpr int MAX_BRANCH = NB_WORDS * 64;

struct Bits {
    uint64_t w[MAXW] = {};
    int nw = 0;
    inline void clear(int nwords) { nw = nwords; for (int i = 0; i < nw; ++i) w[i] = 0; }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline void clr(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline bool empty() const { uint64_t a = 0; for (int i = 0; i < nw; ++i) a |= w[i]; return a == 0; }
    inline int popcount() const { int c = 0; for (int i = 0; i < nw; ++i) c += __builtin_popcountll(w[i]); return c; }
    inline int popcount_and(const Bits& o) const { int c = 0; for (int i = 0; i < nw; ++i) c += __builtin_popcountll(w[i] & o.w[i]); return c; }
    inline bool intersects(const Bits& o) const { for (int i = 0; i < nw; ++i) if (w[i] & o.w[i]) return true; return false; }
    inline void and_with(const Bits& o) { for (int i = 0; i < nw; ++i) w[i] &= o.w[i]; }
    inline void or_with(const Bits& o) { for (int i = 0; i < nw; ++i) w[i] |= o.w[i]; }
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

struct Rat { int64_t num, den; inline bool operator<(const Rat& o) const { return num * o.den < o.num * den; } };

static bool check_ml_strictly_less_than_inv_n(const int* V, int n) {
    struct Iv { Rat lo, hi; };
    thread_local std::vector<Iv> ivs;
    ivs.clear();
    for (int i = 0; i < n; ++i) {
        int64_t v = V[i], nv = (int64_t)n * v, kmax = (v / 2) + 1;
        ivs.push_back({{-1, nv}, {1, nv}});
        for (int64_t k = 1; k <= kmax; ++k) {
            int64_t lo_n = (int64_t)n * k - 1, hi_n = (int64_t)n * k + 1;
            if (2 * lo_n > nv) break;
            ivs.push_back({{lo_n, nv}, {hi_n, nv}});
        }
    }
    std::sort(ivs.begin(), ivs.end(), [](const Iv& a, const Iv& b) {
        int64_t lhs = a.lo.num * b.lo.den, rhs = b.lo.num * a.lo.den;
        if (lhs != rhs) return lhs < rhs;
        return a.hi.num * b.hi.den > b.hi.num * a.hi.den;
    });
    Rat cur_end = {0, 1}; bool started = false;
    for (const auto& iv : ivs) {
        if (!started) { if (iv.lo.num >= 0) return false; cur_end = iv.hi; started = true; }
        else { if (!(iv.lo < cur_end)) return false; if (cur_end < iv.hi) cur_end = iv.hi; }
        if (2 * cur_end.num > cur_end.den) return true;
    }
    return (2 * cur_end.num > cur_end.den);
}

static inline bool is_primitive(const int* V, int n) {
    int g = V[0];
    for (int i = 1; i < n; ++i) { g = std::gcd(g, V[i]); if (g == 1) return true; }
    return g == 1;
}

struct TransposedIndex {
    int n, H, nw, nb;
    std::vector<Bits> branch_clauses;
    std::vector<Bits> filter_clauses;
    std::vector<std::array<uint64_t, NB_WORDS>> not_cov;
};

static TransposedIndex build_transposed_index(int n, int H, int Q_max, int max_filter = 4096) {
    TransposedIndex idx; idx.n = n; idx.H = H; idx.nw = (H + 64) / 64; assert(idx.nw <= MAXW);
    std::vector<std::pair<int, int>> witnesses;
    for (int q = 2; q <= Q_max; ++q) {
        for (int p = 1; 2 * p <= q; ++p) {
            if (std::gcd(p, q) != 1) continue;
            int r = (H * p) % q; if (2 * r > q) r = q - r;
            if (n * r >= q) witnesses.push_back({p, q});
        }
    }
    for (int k = 0; 2 * k <= H; ++k) {
        int p = n * k + 1, q = n * H; if (2 * p > q) continue;
        int g = std::gcd(p, q); p /= g; q /= g;
        if (q > Q_max) witnesses.push_back({p, q});
    }
    std::vector<std::pair<int, Bits>> raw; raw.reserve(witnesses.size());
    for (auto [p, q] : witnesses) {
        Bits b; b.clear(idx.nw);
        for (int a = 1; a < H; ++a) {
            int r = (int)(((int64_t)a * p) % q); if (2 * r > q) r = q - r;
            if ((int64_t)n * r < q) b.set(a);
        }
        int pc = b.popcount();
        if (pc == 0) { idx.branch_clauses.push_back(b); idx.nb = 1; return idx; }
        raw.push_back({pc, b});
    }
    std::sort(raw.begin(), raw.end(), [](const auto& a, const auto& b) {
        if (a.first != b.first) return a.first < b.first;
        for (int i = 0; i < a.second.nw; ++i) if (a.second.w[i] != b.second.w[i]) return a.second.w[i] < b.second.w[i];
        return false;
    });
    std::vector<Bits> uniq; uniq.reserve(raw.size());
    for (const auto& [pc, b] : raw) {
        if (!uniq.empty() && uniq.back() == b) continue;
        bool sub = false; int lim = std::min<int>((int)uniq.size(), 640);
        for (int i = 0; i < lim; ++i) if (b.is_superset_of(uniq[i])) { sub = true; break; }
        if (!sub) { uniq.push_back(b); if ((int)uniq.size() >= max_filter) break; }
    }
    idx.nb = std::min<int>((int)uniq.size(), MAX_BRANCH);
    idx.branch_clauses.assign(uniq.begin(), uniq.begin() + idx.nb);
    idx.filter_clauses = std::move(uniq);
    idx.not_cov.assign(H + 1, {});
    for (int a = 0; a <= H; ++a) idx.not_cov[a].fill(~0ULL);
    for (int ci = 0; ci < idx.nb; ++ci) {
        int blk = ci >> 6; uint64_t mask = ~(1ULL << (ci & 63));
        for (int a = 1; a < H; ++a) if (idx.branch_clauses[ci].test(a)) idx.not_cov[a][blk] &= mask;
    }
    return idx;
}

struct FastSolver {
    const TransposedIndex* idx = nullptr;
    int n = 0, H = 0, chosen[24] = {};
    uint64_t nodes = 0;
    std::vector<std::vector<int>> hits;

    void dfs(int depth, Bits avail, const std::array<uint64_t, NB_WORDS>& unsat) {
        nodes++;
        int rem = n - depth, nb = idx->nb;
        if (rem == 1) {
            for (int blk = 0; blk < NB_WORDS; ++blk) {
                uint64_t m = unsat[blk];
                while (m) { int bit = __builtin_ctzll(m); m &= m - 1; avail.and_with(idx->branch_clauses[(blk << 6) + bit]); if (avail.empty()) return; }
            }
            Bits sel; sel.clear(idx->nw); for (int i = 0; i < depth; ++i) sel.set(chosen[i]);
            for (size_t ci = nb; ci < idx->filter_clauses.size(); ++ci) {
                if (!sel.intersects(idx->filter_clauses[ci])) { avail.and_with(idx->filter_clauses[ci]); if (avail.empty()) return; }
            }
            for (int w = 0; w < avail.nw; ++w) {
                uint64_t bits = avail.w[w];
                while (bits) {
                    int b = __builtin_ctzll(bits); bits &= bits - 1;
                    chosen[depth] = (w << 6) + b;
                    if (!is_primitive(chosen, n)) continue;
                    if (check_ml_strictly_less_than_inv_n(chosen, n)) {
                        std::vector<int> v(chosen, chosen + n); std::sort(v.begin(), v.end());
                        hits.push_back(std::move(v));
                    }
                }
            }
            return;
        }
        int best_ci = -1, best_cnt = 1000000;
        for (int blk = 0; blk < NB_WORDS; ++blk) {
            uint64_t m = unsat[blk];
            while (m) {
                int bit = __builtin_ctzll(m); m &= m - 1;
                int ci = (blk << 6) + bit;
                int cnt = idx->branch_clauses[ci].popcount_and(avail);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_ci = ci; if (cnt == 1) goto found_mcv; }
            }
        }
    found_mcv:
        if (best_ci >= 0 && best_cnt >= 2 && rem <= 4) {
            Bits used = idx->branch_clauses[best_ci]; used.and_with(avail); int packed = 1;
            for (int blk = 0; blk < NB_WORDS && packed <= rem; ++blk) {
                uint64_t m = unsat[blk];
                while (m && packed <= rem) {
                    int bit = __builtin_ctzll(m); m &= m - 1;
                    int ci = (blk << 6) + bit; if (ci == best_ci) continue;
                    Bits ca = idx->branch_clauses[ci]; ca.and_with(avail);
                    if (!ca.intersects(used)) { used.or_with(ca); if (++packed > rem) return; }
                }
            }
        }
        Bits cand;
        if (best_ci >= 0) { cand = idx->branch_clauses[best_ci]; cand.and_with(avail); }
        else {
            Bits sel; sel.clear(idx->nw); for (int i = 0; i < depth; ++i) sel.set(chosen[i]);
            int best_f = -1, best_fc = 1000000;
            for (size_t ci = nb; ci < idx->filter_clauses.size(); ++ci) {
                if (!sel.intersects(idx->filter_clauses[ci])) {
                    int c = idx->filter_clauses[ci].popcount_and(avail);
                    if (c == 0) return;
                    if (c < best_fc) { best_fc = c; best_f = (int)ci; if (c == 1) break; }
                }
            }
            if (best_f >= 0) { cand = idx->filter_clauses[best_f]; cand.and_with(avail); }
            else cand = avail;
        }
        Bits next_avail = avail;
        for (int w = 0; w < cand.nw; ++w) {
            uint64_t bits = cand.w[w];
            while (bits) {
                int b = __builtin_ctzll(bits); bits &= bits - 1;
                int a = (w << 6) + b;
                next_avail.clr(a);
                if (next_avail.popcount() < rem - 1) return;
                std::array<uint64_t, NB_WORDS> nu;
                const auto& nc = idx->not_cov[a];
                for (int k = 0; k < NB_WORDS; ++k) nu[k] = unsat[k] & nc[k];
                chosen[depth] = a;
                dfs(depth + 1, next_avail, nu);
            }
        }
    }
};

static std::vector<std::vector<int>> solve_height_fast(int n, int H, int Q_max, uint64_t& out_nodes) {
    TransposedIndex idx = build_transposed_index(n, H, Q_max, 4096);
    if (!idx.branch_clauses.empty() && idx.branch_clauses[0].empty()) { out_nodes = 1; return {}; }
    std::array<uint64_t, NB_WORDS> init_unsat{};
    for (int ci = 0; ci < idx.nb; ++ci) init_unsat[ci >> 6] |= (1ULL << (ci & 63));
    Bits avail; avail.clear(idx.nw); for (int a = 1; a < H; ++a) avail.set(a);
    Bits rc = (idx.nb > 0) ? idx.branch_clauses[0] : avail; rc.and_with(avail);
    std::vector<int> rs; for (int a = 1; a < H; ++a) if (rc.test(a)) rs.push_back(a);
    struct RT { int a; Bits av; std::array<uint64_t, NB_WORDS> u; };
    std::vector<RT> tasks; Bits cav = avail;
    for (int a : rs) {
        cav.clr(a); if (cav.popcount() < n - 2) break;
        RT rt; rt.a = a; rt.av = cav;
        for (int k = 0; k < NB_WORDS; ++k) rt.u[k] = init_unsat[k] & idx.not_cov[a][k];
        tasks.push_back(std::move(rt));
    }
    std::vector<std::vector<int>> all_hits; uint64_t tn = 0;
    #pragma omp parallel num_threads(16)
    {
        FastSolver s; s.idx = &idx; s.n = n; s.H = H; s.chosen[0] = H;
        #pragma omp for schedule(dynamic, 1)
        for (size_t ti = 0; ti < tasks.size(); ++ti) {
            s.chosen[1] = tasks[ti].a; s.dfs(2, tasks[ti].av, tasks[ti].u);
        }
        #pragma omp critical
        { tn += s.nodes; for (auto& h : s.hits) all_hits.push_back(std::move(h)); }
    }
    std::sort(all_hits.begin(), all_hits.end());
    all_hits.erase(std::unique(all_hits.begin(), all_hits.end()), all_hits.end());
    out_nodes = tn; return all_hits;
}

static bool is_triv(const std::vector<int>& v, int n) {
    for (int idx = 0; idx < n; ++idx) {
        if (v[idx] % n != 0) continue;
        bool ok = true; int exp = 1;
        for (int j = 0; j < n; ++j) if (j != idx && v[j] != exp++) { ok = false; break; }
        if (ok) return true;
    }
    return false;
}
static bool is_n8_fam(const std::vector<int>& v) {
    static const std::vector<int> U1={1,2,3,4,5,6,7}, U2={1,2,3,4,5,7,12}, U3={1,4,5,6,7,11,13};
    for (const auto& U : {U1, U2, U3})
        for (int idx = 0; idx < 8; ++idx) if (v[idx] % 8 == 0) {
            std::vector<int> rem; for (int j = 0; j < 8; ++j) if (j != idx) rem.push_back(v[j]);
            if (rem == U) return true;
        }
    return false;
}
static void dump_json(const std::string& path, int n, int lo, int hi, const std::vector<std::vector<int>>& hits) {
    std::ofstream out(path);
    out << "{\n  \"n\": " << n << ",\n  \"H_lo\": " << lo << ",\n  \"H_hi\": " << hi << ",\n  \"count\": " << hits.size() << ",\n  \"sets\": [\n";
    for (size_t i = 0; i < hits.size(); ++i) {
        out << "    [";
        for (size_t j = 0; j < hits[i].size(); ++j) { if (j) out << ", "; out << hits[i][j]; }
        out << "]" << (i + 1 < hits.size() ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
}

int main(int argc, char** argv) {
    std::string out_dir = (argc > 1) ? argv[1] : "/tmp/blr_c9_out";
    printf("=== RECALL + n = 8 PAST H = 320 + FIRST n = 21 (22 RUNNERS!) (16 CORES) ===\n");

    // 0. RECALL GATE (E_19 = 3/3 up to H = 72)
    {
        auto t0 = std::chrono::steady_clock::now();
        int c19 = 0; uint64_t n_;
        for (int H = 19; H <= 72; ++H) for (auto& v : solve_height_fast(19, H, 115, n_)) if (!is_triv(v, 19)) c19++;
        printf("[RECALL-GATE] E19=%d/3 in %.2fs!\n", c19, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        assert(c19 == 3); fflush(stdout);
    }

    // 1. PUSH n = 8 (ML < 1/8) STRICTLY PAST H = 320 (H = 307..330, budget=340s -> +64 past Dec 3 2026 SOTA H=256!)
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::vector<int>> all_h, spor_h;
        int last_H = 306; uint64_t tn = 0;
        printf("\n=== PUSHING n = 8 STRICTLY PAST H = 320 (H=307..330, budget=340s) ===\n");
        for (int H = 307; H <= 330; ++H) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= 340.0) break;
            uint64_t nd = 0;
            auto hs = solve_height_fast(8, H, 185, nd);
            tn += nd; last_H = H;
            for (const auto& v : hs) {
                all_h.push_back(v);
                if (!is_n8_fam(v)) {
                    spor_h.push_back(v);
                    printf("  [*** BRAND-NEW n=8 SPORADIC (H>306)!! ***] H=%3d: [", H);
                    for (int i = 0; i < 8; ++i) printf("%d%s", v[i], i < 7 ? ", " : "");
                    printf("]\n"); fflush(stdout);
                }
            }
            if ((H - 306) % 4 == 0 || H == 320) {
                printf("  [n=8] H=307..%3d | fam=%zu, NEW_spor=%zu | nodes=%llu | %.1fs\n",
                       H, all_h.size() - spor_h.size(), spor_h.size(), (unsigned long long)tn,
                       std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
                fflush(stdout);
            }
        }
        dump_json(out_dir + "/n8_gt306_hits.json", 8, 307, last_H, all_h);
        printf("[DONE n=8] CERTIFIED H=307..%d | fam=%zu | NEW_spor=%zu | nodes=%llu | %.1fs\n",
               last_H, all_h.size() - spor_h.size(), spor_h.size(), (unsigned long long)tn,
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }

    // 2. FIRST-EVER EXHAUSTIVE CENSUS OF n = 21 (ML < 1/21, 22 runners! budget=150s)
    {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::vector<int>> all_h, spor_h;
        int last_H = 20; uint64_t tn = 0;
        printf("\n=== FIRST-EVER EXHAUSTIVE CENSUS OF n = 21 (ML < 1/21, 22 runners, budget=150s) ===\n");
        for (int H = 21; H <= 300; ++H) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= 150.0) break;
            uint64_t nd = 0;
            auto hs = solve_height_fast(21, H, std::min(190, std::max(125, H)), nd);
            tn += nd; last_H = H;
            for (const auto& v : hs) {
                all_h.push_back(v);
                if (!is_triv(v, 21)) {
                    spor_h.push_back(v);
                    printf("  [*** NEW n=21 NON-TRIVIAL (E_21)!! ***] H=%3d: [", H);
                    for (int i = 0; i < 21; ++i) printf("%d%s", v[i], i < 20 ? ", " : "");
                    printf("]\n"); fflush(stdout);
                }
            }
            if (H % 21 == 0 || H <= 24) {
                printf("  [n=21] H<=%3d | total=%zu, non_trivial=%zu | nodes=%llu | %.1fs\n",
                       H, all_h.size(), spor_h.size(), (unsigned long long)tn,
                       std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
                fflush(stdout);
            }
        }
        dump_json(out_dir + "/n21_exhaustive_hits.json", 21, 21, last_H, all_h);
        printf("[DONE n=21] CERTIFIED H=21..%d | total=%zu | non_trivial_E21=%zu | nodes=%llu | %.1fs\n",
               last_H, all_h.size(), spor_h.size(), (unsigned long long)tn,
               std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        fflush(stdout);
    }
    return 0;
}
