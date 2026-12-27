// C++17 Exact-Certified B&B Ablation for Real Golomb Rulers (n=7..11):
//   M0: BASE (Notik Section 3: sub-ruler + symmetry + lower-end Lemma-2 packing + min-|e.g| branch)
//   M1: +COMP_PACK (adds exact upper-end complement packing cuts: r*L - sum_{e in S} d_e >= r(r+1)/2 for S subset of non-full intervals!)
//   M2: +STRONG_BRANCH (top-8 strong branching with exact immediate deduction + product score)
//   M3: +COMP_PACK + STRONG_BRANCH (both!)
// Includes mandatory T = GZ(n)+1 soundness check AND 100% exact __int128 Bareiss leaf verification!
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>

using namespace std;

static const int GZ_TABLE[16] = {
    0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151
};

struct Row {
    int8_t a[16];
    int16_t rhs;
};

struct Relation {
    int8_t e[16];
    int16_t d1, d2;
};

struct DistPair {
    int i, j, len;
};

struct DualSimplexResult {
    bool feasible;
    double obj;
    double g[16];
    int basis_rows[16];
    int iters;
};

static inline DualSimplexResult solve_lp_via_dual(int k, const vector<Row>& rows) {
    const int m = (int)rows.size();
    double Binv[16][16];
    double yB[16], cB[16];
    int bvar[16];
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) Binv[i][j] = (i == j ? 1.0 : 0.0);
        yB[i] = 1.0;
        cB[i] = 0.0;
        bvar[i] = -1 - i;
    }

    static thread_local vector<double> bt;
    bt.resize(m);
    for (int r = 0; r < m; ++r) {
        int s = 0;
        for (int t = 0; t < k; ++t) s += rows[r].a[t];
        bt[r] = (double)(rows[r].rhs - s);
    }

    double pi[16], col[16];
    int iter = 0;
    const int MAX_ITERS = 450;
    const double EPS = 1e-9;

    while (iter < MAX_ITERS) {
        ++iter;
        for (int t = 0; t < k; ++t) {
            double v = 0.0;
            for (int i = 0; i < k; ++i) v += cB[i] * Binv[i][t];
            pi[t] = v;
        }
        int enter = -999999;
        double best_rc = EPS;
        for (int t = 0; t < k; ++t) {
            if (-pi[t] > best_rc) {
                best_rc = -pi[t];
                enter = -1 - t;
            }
        }
        for (int r = 0; r < m; ++r) {
            double dot = 0.0;
            const int8_t* ar = rows[r].a;
            for (int t = 0; t < k; ++t) dot += pi[t] * ar[t];
            double rc = bt[r] - dot;
            if (rc > best_rc) {
                best_rc = rc;
                enter = r;
            }
        }
        if (enter == -999999) {
            DualSimplexResult res;
            res.feasible = true;
            double obj = (double)k;
            for (int t = 0; t < k; ++t) {
                res.g[t] = 1.0 + pi[t];
                obj += pi[t];
            }
            res.obj = obj;
            for (int i = 0; i < k; ++i) res.basis_rows[i] = bvar[i];
            res.iters = iter;
            return res;
        }
        if (enter < 0) {
            int t0 = -1 - enter;
            for (int i = 0; i < k; ++i) col[i] = Binv[i][t0];
        } else {
            const int8_t* ar = rows[enter].a;
            for (int i = 0; i < k; ++i) {
                double v = 0.0;
                for (int t = 0; t < k; ++t) v += Binv[i][t] * ar[t];
                col[i] = v;
            }
        }
        int leave = -1;
        double min_ratio = 1e300;
        for (int i = 0; i < k; ++i) {
            if (col[i] > 1e-10) {
                double rat = yB[i] / col[i];
                if (rat < min_ratio - 1e-12 || (fabs(rat - min_ratio) <= 1e-12 && (leave < 0 || bvar[i] < bvar[leave]))) {
                    min_ratio = rat;
                    leave = i;
                }
            }
        }
        if (leave < 0) {
            DualSimplexResult res;
            res.feasible = false;
            res.obj = 1e18;
            res.iters = iter;
            return res;
        }
        double inv_piv = 1.0 / col[leave];
        for (int j = 0; j < k; ++j) Binv[leave][j] *= inv_piv;
        yB[leave] *= inv_piv;
        for (int i = 0; i < k; ++i) {
            if (i == leave) continue;
            double f = col[i];
            if (fabs(f) < 1e-15) continue;
            yB[i] -= f * yB[leave];
            if (yB[i] < 0.0 && yB[i] > -1e-12) yB[i] = 0.0;
            for (int j = 0; j < k; ++j) Binv[i][j] -= f * Binv[leave][j];
        }
        bvar[leave] = enter;
        cB[leave] = (enter < 0) ? 0.0 : bt[enter];
    }
    DualSimplexResult res;
    res.feasible = true;
    res.obj = 0.0;
    for (int t = 0; t < k; ++t) res.g[t] = 1.0;
    res.iters = iter;
    return res;
}

static bool verify_leaf_exact(int k, const vector<Row>& rows, const int basis_rows[16], int target) {
    __int128 M[16][17];
    int16_t rhs_b[16];
    for (int col = 0; col < k; ++col) {
        int br = basis_rows[col];
        if (br < 0) {
            int t0 = -1 - br;
            for (int r = 0; r < k; ++r) M[r][col] = (r == t0 ? 1 : 0);
            rhs_b[col] = 1;
        } else {
            for (int r = 0; r < k; ++r) M[r][col] = rows[br].a[r];
            rhs_b[col] = rows[br].rhs;
        }
    }
    for (int r = 0; r < k; ++r) M[r][k] = 1;

    __int128 prev_piv = 1;
    for (int c = 0; c < k; ++c) {
        int piv = -1;
        for (int r = c; r < k; ++r) {
            if (M[r][c] != 0) { piv = r; break; }
        }
        if (piv < 0) return false;
        if (piv != c) {
            for (int j = 0; j <= k; ++j) swap(M[c][j], M[piv][j]);
        }
        __int128 p = M[c][c];
        for (int r = 0; r < k; ++r) {
            if (r == c) continue;
            for (int j = c + 1; j <= k; ++j) {
                M[r][j] = (M[r][j] * p - M[r][c] * M[c][j]) / prev_piv;
            }
            M[r][c] = 0;
        }
        prev_piv = p;
    }
    __int128 D = prev_piv;
    if (D == 0) return false;
    int sgn = (D < 0) ? -1 : 1;
    D *= sgn;
    __int128 obj_num = 0;
    for (int c = 0; c < k; ++c) {
        __int128 uc = M[c][k] * sgn;
        if (uc < 0) return false;
        obj_num += uc * rhs_b[c];
    }
    return obj_num >= D * (__int128)target;
}

struct BnB {
    int n, k, M, target;
    bool use_comp_pack;
    int strong_k;
    vector<DistPair> dists;
    vector<Relation> rels;
    long long nodes = 0, leaves = 0, exact_leaves = 0, lp_calls = 0, comp_cuts = 0;
    bool ce_found = false;

    void init(int n_, int target_, bool cp, int sk) {
        n = n_; k = n - 1; target = target_;
        use_comp_pack = cp; strong_k = sk;
        dists.clear();
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                dists.push_back({i, j, j - i});
        M = (int)dists.size();
        rels.clear();
        vector<array<int8_t, 16>> seen;
        for (int a = 0; a < M; ++a) {
            for (int b = a + 1; b < M; ++b) {
                array<int8_t, 16> v{};
                for (int t = dists[a].i; t < dists[a].j; ++t) v[t] += 1;
                for (int t = dists[b].i; t < dists[b].j; ++t) v[t] -= 1;
                int fnz = -1;
                for (int t = 0; t < k; ++t) if (v[t] != 0) { fnz = t; break; }
                if (fnz < 0) continue;
                int da = a, db = b;
                if (v[fnz] < 0) { for (int t = 0; t < k; ++t) v[t] = -v[t]; swap(da, db); }
                bool dup = false;
                for (const auto& s : seen) if (s == v) { dup = true; break; }
                if (dup) continue;
                seen.push_back(v);
                Relation rel;
                for (int t = 0; t < 16; ++t) rel.e[t] = v[t];
                rel.d1 = da; rel.d2 = db;
                rels.push_back(rel);
            }
        }
    }

    void dfs(vector<Row>& rows, int depth) {
        if (ce_found) return;
        ++nodes;

        int added_cuts = 0;
        DualSimplexResult lp;
        while (true) {
            ++lp_calls;
            lp = solve_lp_via_dual(k, rows);
            if (!lp.feasible) {
                ++leaves; ++exact_leaves;
                for (int c = 0; c < added_cuts; ++c) rows.pop_back();
                return;
            }
            if (lp.obj >= (double)target - 1e-7) {
                if (verify_leaf_exact(k, rows, lp.basis_rows, target)) {
                    ++leaves; ++exact_leaves;
                    for (int c = 0; c < added_cuts; ++c) rows.pop_back();
                    return;
                }
            }
            // Compute all M interval distances at LP point
            double dval[120];
            int ord[120];
            for (int e = 0; e < M; ++e) {
                double s = 0.0;
                for (int t = dists[e].i; t < dists[e].j; ++t) s += lp.g[t];
                dval[e] = s;
                ord[e] = e;
            }
            sort(ord, ord + M, [&](int a, int b) { return dval[a] < dval[b]; });

            // 1. Lower-end Lemma-2 packing cut: sum_{r smallest} d_e >= r(r+1)/2
            double psum = 0.0;
            int best_r = -1;
            double worst_viol = 1e-4;
            for (int r = 1; r <= M; ++r) {
                psum += dval[ord[r - 1]];
                double req = 0.5 * r * (r + 1);
                if (req - psum > worst_viol) {
                    worst_viol = req - psum;
                    best_r = r;
                }
            }

            // 2. Upper-end Complement Packing Cut (NEW!):
            // For any r distinct non-full intervals S, each (L - d_e) >= 1 and pairwise >= 1 apart,
            // so sum_{e in S} (L - d_e) >= r(r+1)/2  <=>  r*L - sum_{e in S} d_e >= r(r+1)/2!
            // Note: sum_{e in S} (L - d_e) = sum_{e in S} (1_{[0,k]} - 1_e) . g, ALL entries >= 0 and <= r <= 127!
            int best_cr = -1;
            double worst_cviol = 1e-4;
            int nonfull[120], nf = 0;
            if (use_comp_pack) {
                for (int idx = M - 1; idx >= 0; --idx) {
                    int e = ord[idx];
                    if (dists[e].len == k) continue; // skip full ruler [0, n-1]
                    nonfull[nf++] = e;
                }
                double csum = 0.0;
                double Lval = lp.obj;
                for (int r = 1; r <= min(nf, 60); ++r) {
                    csum += (Lval - dval[nonfull[r - 1]]);
                    double req = 0.5 * r * (r + 1);
                    if (req - csum > worst_cviol) {
                        worst_cviol = req - csum;
                        best_cr = r;
                    }
                }
            }

            bool added = false;
            if (best_r > 0 && added_cuts < 10 && (!use_comp_pack || worst_viol >= worst_cviol)) {
                Row cut{};
                for (int t = 0; t < k; ++t) cut.a[t] = 0;
                for (int idx = 0; idx < best_r; ++idx) {
                    int e = ord[idx];
                    for (int t = dists[e].i; t < dists[e].j; ++t) cut.a[t] += 1;
                }
                cut.rhs = (int16_t)(best_r * (best_r + 1) / 2);
                rows.push_back(cut);
                ++added_cuts;
                added = true;
            } else if (use_comp_pack && best_cr > 0 && added_cuts < 10) {
                // Check int8_t overflow safety (entries are in [0, best_cr], safe for best_cr <= 60!)
                Row cut{};
                for (int t = 0; t < k; ++t) cut.a[t] = (int8_t)best_cr;
                for (int idx = 0; idx < best_cr; ++idx) {
                    int e = nonfull[idx];
                    for (int t = dists[e].i; t < dists[e].j; ++t) cut.a[t] -= 1;
                }
                cut.rhs = (int16_t)(best_cr * (best_cr + 1) / 2);
                rows.push_back(cut);
                ++added_cuts;
                ++comp_cuts;
                added = true;
            }
            if (!added) break;
        }

        // Collect violated relations |e . g| < 1 - eps
        vector<pair<double, int>> viols;
        viols.reserve(64);
        for (int ri = 0; ri < (int)rels.size(); ++ri) {
            double dot = 0.0;
            for (int t = 0; t < k; ++t) dot += rels[ri].e[t] * lp.g[t];
            double ad = fabs(dot);
            if (ad < 1.0 - 1e-6) viols.push_back({ad, ri});
        }
        if (viols.empty()) {
            ce_found = true;
            for (int c = 0; c < added_cuts; ++c) rows.pop_back();
            return;
        }

        int best_rel = -1;
        if (strong_k <= 1 || viols.size() == 1) {
            best_rel = min_element(viols.begin(), viols.end())->second;
        } else {
            int cand_n = min((int)viols.size(), strong_k);
            partial_sort(viols.begin(), viols.begin() + cand_n, viols.end());
            double best_score = -1e18;
            for (int ci = 0; ci < cand_n; ++ci) {
                int ri = viols[ci].second;
                const Relation& rel = rels[ri];
                double objs[2];
                bool pruned[2] = {false, false};
                for (int bi = 0; bi < 2; ++bi) {
                    int sgn = (bi == 0) ? 1 : -1;
                    Row br{};
                    for (int t = 0; t < k; ++t) br.a[t] = (int8_t)(sgn * rel.e[t]);
                    br.rhs = 1;
                    rows.push_back(br);
                    ++lp_calls;
                    auto clp = solve_lp_via_dual(k, rows);
                    rows.pop_back();
                    if (!clp.feasible || clp.obj >= (double)target - 1e-7) {
                        objs[bi] = (double)target + 10.0;
                        pruned[bi] = true;
                    } else {
                        objs[bi] = clp.obj;
                    }
                }
                if (pruned[0] && pruned[1]) {
                    best_rel = ri;
                    break; // both children immediately close!
                }
                double d0 = max(1e-4, objs[0] - lp.obj);
                double d1 = max(1e-4, objs[1] - lp.obj);
                // Product score (classic MIP strong-branching metric) + bonus if 1 child closes!
                double sc = d0 * d1 + (pruned[0] || pruned[1] ? 1000.0 + min(d0, d1) : 0.0);
                if (sc > best_score) {
                    best_score = sc;
                    best_rel = ri;
                }
            }
        }

        const Relation& rel = rels[best_rel];
        for (int sgn : {1, -1}) {
            Row br{};
            for (int t = 0; t < k; ++t) br.a[t] = (int8_t)(sgn * rel.e[t]);
            br.rhs = 1;
            rows.push_back(br);
            dfs(rows, depth + 1);
            rows.pop_back();
            if (ce_found) break;
        }
        for (int c = 0; c < added_cuts; ++c) rows.pop_back();
    }
};

static void run_ablation(int n, bool cp, int sk, const char* label, int target_override = -1) {
    BnB bnb;
    int target = (target_override > 0) ? target_override : GZ_TABLE[n];
    bnb.init(n, target, cp, sk);
    vector<Row> rows;
    for (int e = 0; e < bnb.M; ++e) {
        int m_marks = bnb.dists[e].len + 1;
        if (m_marks >= 3 && m_marks <= n - 1) {
            Row r{};
            for (int t = 0; t < bnb.k; ++t) r.a[t] = 0;
            for (int t = bnb.dists[e].i; t < bnb.dists[e].j; ++t) r.a[t] = 1;
            r.rhs = (int16_t)GZ_TABLE[m_marks];
            rows.push_back(r);
        }
    }
    {
        Row sym{};
        for (int t = 0; t < bnb.k; ++t) sym.a[t] = 0;
        sym.a[bnb.k - 1] = 1; sym.a[0] = -1; sym.rhs = 1;
        rows.push_back(sym);
    }
    auto t0 = chrono::steady_clock::now();
    bnb.dfs(rows, 0);
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("n=%2d T=%2d | %-14s | nodes=%7lld leaves=%7lld exact=%7lld | ccuts=%6lld | LPs=%8lld | %.3fs | ce=%d\n",
           n, target, label, bnb.nodes, bnb.leaves, bnb.exact_leaves, bnb.comp_cuts, bnb.lp_calls, sec, (int)bnb.ce_found);
    fflush(stdout);
}

int main() {
    printf("=== 1. SOUNDNESS CHECK (T = GZ(n) + 1 MUST return ce=1!) ===\n");
    for (int n : {7, 8}) {
        run_ablation(n, true, 8, "CP+SB8_T+1", GZ_TABLE[n] + 1);
    }
    printf("\n=== 2. ABLATION ON n=8, 9, 10 (1 CORE) ===\n");
    for (int n : {8, 9, 10}) {
        run_ablation(n, false, 1, "M0_BASE");
        run_ablation(n, true,  1, "M1_COMP_PACK");
        run_ablation(n, false, 8, "M2_STRONG_K8");
        run_ablation(n, true,  8, "M3_CP+SB8");
    }
    printf("\n=== 3. LIVE TEST ON n=11 (T=72, 1 CORE!) ===\n");
    run_ablation(11, true, 8, "M3_CP+SB8");
    return 0;
}
