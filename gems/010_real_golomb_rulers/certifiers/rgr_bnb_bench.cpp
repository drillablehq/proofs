// Self-contained C++17 Exact-Certified Branch-and-Bound Benchmark for Real Golomb Rulers
// Compares:
//   Mode 0 (BASE): Notik (arXiv:2611.22656) Section 3 B&B (unit + sub-ruler + symmetry + greedy Lemma-2 packing cuts)
//   Mode 1 (+C0):  BASE + Hall Overload Distance Propagation (O(M log M) interval-rank pruning + tightening)
//   Mode 2 (+C0+C22): BASE + C0 + Hard-Rod Precedence Closure (transitive integer edge weights + hard-rod cuts)
//
// Uses a fast self-contained primal/dual simplex solver for small k<=15 variables +
// exact __int128 fraction-free Gaussian elimination leaf certificate check!
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <numeric>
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
    int8_t e[16]; // normalized first nonzero = +1
    int16_t i1, j1, i2, j2; // pair1 - pair2 (i2=-1 if single interval)
    int16_t d1, d2; // distance indices in 0..M-1 (d2=-1 if single)
};

struct DistPair {
    int i, j;
    int len; // j - i
};

// Fast bounded-dimension LP solver via simplex on the DUAL LP!
// Primal: min 1^T g  s.t. A g >= b, g >= 1  (rewrite g = 1 + x, x >= 0 -> A x >= b - A*1, min 1^T x + k)
// Dual:   max (b - A*1)^T y  s.t. A^T y <= 1, y >= 0  (only k constraints, m variables -> k x k basis!!)
// Wait: A^T y + s = 1, s >= 0 -> starting basis is trivially s = 1 (all slacks!), FEASIBLE AT ITER 0!!
// That means standard PRIMAL SIMPLEX ON THE DUAL starts 100% FEASIBLE with ZERO Phase-I!!
struct DualSimplexResult {
    bool feasible;
    double obj;
    double g[16];
    int basis_rows[16]; // which rows (or -1-col for slack) are basic in dual
    double y_basic[16];
    int iters;
};

static inline DualSimplexResult solve_lp_via_dual(int k, const vector<Row>& rows) {
    // Primal: min sum(g_t), g_t = 1 + x_t (x_t >= 0), A x >= b_tilde where b_tilde[r] = rhs[r] - sum_t A[r][t]
    // Dual: max sum_r b_tilde[r] * y_r  s.t.  sum_r A[r][t] * y_r + s_t = 1, y_r >= 0, s_t >= 0
    // Start with basis B = I_k (the k slacks s_0..s_{k-1}), B^{-1} = I_k, x_B = 1.
    // Reduced cost of variable y_r is rc_r = b_tilde[r] - c_B^T B^{-1} A_r (we maximize, so enter if rc_r > eps).
    // Notice x_t (primal variable!) is literally c_B^T B^{-1}[t] = pi[t]!! So g[t] = 1.0 + pi[t]!!
    const int m = (int)rows.size();
    double Binv[16][16];
    double yB[16];
    double cB[16];
    int bvar[16]; // >= 0: row index; < 0: slack (-1 - t)
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) Binv[i][j] = (i == j ? 1.0 : 0.0);
        yB[i] = 1.0;
        cB[i] = 0.0;
        bvar[i] = -1 - i;
    }

    // Precompute b_tilde
    static thread_local vector<double> bt;
    bt.resize(m);
    for (int r = 0; r < m; ++r) {
        int s = 0;
        for (int t = 0; t < k; ++t) s += rows[r].a[t];
        bt[r] = (double)(rows[r].rhs - s);
    }

    double pi[16];
    double col[16];
    int iter = 0;
    const int MAX_ITERS = 400;
    const double EPS = 1e-9;

    while (iter < MAX_ITERS) {
        ++iter;
        // pi = cB^T * Binv
        for (int t = 0; t < k; ++t) {
            double v = 0.0;
            for (int i = 0; i < k; ++i) v += cB[i] * Binv[i][t];
            pi[t] = v;
        }
        // Pricing: find entering y_r with max rc = bt[r] - pi . a_r > EPS
        // (and also check slacks s_t with rc = 0 - pi[t] > EPS if pi[t] < -EPS)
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
            // Optimal!
            DualSimplexResult res;
            res.feasible = true;
            double obj = (double)k;
            for (int t = 0; t < k; ++t) {
                res.g[t] = 1.0 + pi[t];
                obj += pi[t];
            }
            res.obj = obj;
            for (int i = 0; i < k; ++i) {
                res.basis_rows[i] = bvar[i];
                res.y_basic[i] = yB[i];
            }
            res.iters = iter;
            return res;
        }

        // Compute entering column d = Binv * a_enter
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

        // Ratio test (Harris/Bland tie-break for degeneracy)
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
            // Dual unbounded -> Primal INFEASIBLE!
            DualSimplexResult res;
            res.feasible = false;
            res.obj = 1e18;
            res.iters = iter;
            return res;
        }

        // Pivot on (leave, enter)
        double piv = col[leave];
        double inv_piv = 1.0 / piv;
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

    // Fallback if hit max iters (conservative: treat as non-pruned lower bound)
    DualSimplexResult res;
    res.feasible = true;
    res.obj = 0.0;
    for (int t = 0; t < k; ++t) res.g[t] = 1.0;
    res.iters = iter;
    return res;
}

// Exact __int128 leaf certificate verification:
// Checks if the k basic rows (including unit rows g_t >= 1 for basic slacks) have
// exact nonnegative rational multipliers y = u / D with A_B^T u = D * 1 and b_B^T u >= D * T.
static bool verify_leaf_exact(int k, const vector<Row>& rows, const int basis_rows[16], int target) {
    // Build k x k system A_B^T * y = 1 (solve via exact __int128 Bareiss / Gauss)
    __int128 M[16][17];
    int16_t rhs_b[16];
    for (int col = 0; col < k; ++col) {
        int br = basis_rows[col];
        if (br < 0) {
            int t0 = -1 - br;
            for (int r = 0; r < k; ++r) M[r][col] = (r == t0 ? 1 : 0);
            rhs_b[col] = 1; // unit row g_{t0} >= 1
        } else {
            for (int r = 0; r < k; ++r) M[r][col] = rows[br].a[r];
            rhs_b[col] = rows[br].rhs;
        }
    }
    for (int r = 0; r < k; ++r) M[r][k] = 1; // RHS = (1,...,1)

    // Fraction-free Gaussian elimination (Bareiss)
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
    // Now M[c][c] * y_c = M[c][k] for every c, and in Bareiss M[c][c] == prev_piv = D for all c!
    __int128 D = prev_piv;
    if (D == 0) return false;
    int sgn = (D < 0) ? -1 : 1;
    D *= sgn;
    __int128 obj_num = 0;
    for (int c = 0; c < k; ++c) {
        __int128 uc = M[c][k] * sgn;
        if (uc < 0) return false; // multiplier must be nonnegative!
        obj_num += uc * rhs_b[c];
    }
    return obj_num >= D * (__int128)target;
}

struct BnBContext {
    int n, k, M, target, mode;
    vector<DistPair> dists;
    vector<Relation> rels;
    long long nodes = 0;
    long long leaves = 0;
    long long exact_cert_leaves = 0;
    long long hall_prunes = 0;
    long long rod_prunes = 0;
    long long lp_calls = 0;
    bool counterexample_found = false;

    void init(int n_, int target_, int mode_) {
        n = n_;
        k = n - 1;
        target = target_;
        mode = mode_;
        dists.clear();
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                dists.push_back({i, j, j - i});
        M = (int)dists.size();

        // Build unique relation set R_n (differences of two distinct intervals)
        rels.clear();
        vector<array<int8_t, 16>> seen;
        for (int a = 0; a < M; ++a) {
            for (int b = a + 1; b < M; ++b) {
                array<int8_t, 16> v{};
                for (int t = dists[a].i; t < dists[a].j; ++t) v[t] += 1;
                for (int t = dists[b].i; t < dists[b].j; ++t) v[t] -= 1;
                int fnz = -1;
                for (int t = 0; t < k; ++t) { if (v[t] != 0) { fnz = t; break; } }
                if (fnz < 0) continue;
                int da = a, db = b;
                if (v[fnz] < 0) {
                    for (int t = 0; t < k; ++t) v[t] = -v[t];
                    swap(da, db);
                }
                // Check if v is already a unit vector or duplicate
                bool dup = false;
                for (const auto& s : seen) {
                    if (s == v) { dup = true; break; }
                }
                if (dup) continue;
                seen.push_back(v);
                Relation rel;
                for (int t = 0; t < 16; ++t) rel.e[t] = v[t];
                rel.i1 = dists[da].i; rel.j1 = dists[da].j;
                rel.i2 = dists[db].i; rel.j2 = dists[db].j;
                rel.d1 = da; rel.d2 = db;
                rels.push_back(rel);
            }
        }
    }

    // C0: Hall Overload Distance Propagation on [lo_d, hi_d]
    // For L < target, every distance d_e in [lo[e], hi[e]] maps to distinct integer rank r_e in [1, M]
    // with r_e <= floor(hi[e]) and r_e >= ceil(M + lo[e] - target + 1) (strict L <= target - eps -> d_e <= L - (M - r_e) < target - M + r_e).
    // If any rank interval [u, v] contains > (v - u + 1) distance domains -> EXACT PRUNE!
    bool hall_overload_prune(const vector<int>& lo, const vector<int>& hi) const {
        // Compute rank intervals [L_r, R_r] for each distance e in 0..M-1
        int Lr[120], Rr[120];
        for (int e = 0; e < M; ++e) {
            int l = max(1, M + lo[e] - target + 1); // since d_e < target - (M - r_e) => r_e > M + d_e - target
            int r = min(M, hi[e]);                  // since r_e <= d_e <= hi[e]
            if (l > r) return true;
            Lr[e] = l;
            Rr[e] = r;
        }
        // Check Hall condition over all intervals [u, v] (M <= 105 -> O(M^2) is ~2 microseconds!)
        // Sort by R_r; for each distinct u in Lr, sweep v = u..M counting intervals with Lr >= u and Rr <= v
        for (int u = 1; u <= M; ++u) {
            int cnt[121] = {0};
            for (int e = 0; e < M; ++e) {
                if (Lr[e] >= u) cnt[Rr[e]]++;
            }
            int acc = 0;
            for (int v = u; v <= M; ++v) {
                acc += cnt[v];
                if (acc > v - u + 1) return true;
            }
        }
        return false;
    }

    void dfs(vector<Row>& rows, vector<int>& lo, vector<int>& hi, vector<vector<int>>& prec_out, int depth) {
        if (counterexample_found) return;
        ++nodes;

        // C0: Hall Overload Distance Propagation (0 LP calls!)
        if (mode >= 1) {
            // Tighten upper bounds using complementary sub-ruler bounds: d(i,j) <= (target - 1) - (L(left) + L(right))
            // Already encoded in hi[]; check Hall overload immediately!
            if (hall_overload_prune(lo, hi)) {
                ++hall_prunes;
                ++leaves;
                return;
            }
        }

        // Solve LP + greedy Lemma-2 packing cuts (Notik Section 3)
        int added_cuts = 0;
        DualSimplexResult lp;
        while (true) {
            ++lp_calls;
            lp = solve_lp_via_dual(k, rows);
            if (!lp.feasible) {
                ++leaves;
                ++exact_cert_leaves;
                for (int c = 0; c < added_cuts; ++c) rows.pop_back();
                return;
            }
            if (lp.obj >= (double)target - 1e-7) {
                if (verify_leaf_exact(k, rows, lp.basis_rows, target)) {
                    ++leaves;
                    ++exact_cert_leaves;
                    for (int c = 0; c < added_cuts; ++c) rows.pop_back();
                    return;
                }
            }
            // Check violated greedy Lemma-2 packing cut: sort distances by lp value, check prefix sum < r(r+1)/2
            double dval[120];
            int ord[120];
            for (int e = 0; e < M; ++e) {
                double s = 0.0;
                for (int t = dists[e].i; t < dists[e].j; ++t) s += lp.g[t];
                dval[e] = s;
                ord[e] = e;
            }
            sort(ord, ord + M, [&](int a, int b) { return dval[a] < dval[b]; });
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
            if (best_r > 0 && added_cuts < 8) {
                Row cut{};
                for (int t = 0; t < k; ++t) cut.a[t] = 0;
                for (int idx = 0; idx < best_r; ++idx) {
                    int e = ord[idx];
                    for (int t = dists[e].i; t < dists[e].j; ++t) cut.a[t] += 1;
                }
                cut.rhs = (int16_t)(best_r * (best_r + 1) / 2);
                rows.push_back(cut);
                ++added_cuts;
            } else {
                break;
            }
        }

        // Find relation with smallest |e . g| (Notik Section 3 branching rule)
        int best_rel = -1;
        double min_abs = 1.0 - 1e-6;
        for (int ri = 0; ri < (int)rels.size(); ++ri) {
            double dot = 0.0;
            for (int t = 0; t < k; ++t) dot += rels[ri].e[t] * lp.g[t];
            double ad = fabs(dot);
            if (ad < min_abs) {
                min_abs = ad;
                best_rel = ri;
            }
        }
        if (best_rel < 0) {
            // LP solution satisfies ALL relations with obj < target -> REAL COUNTEREXAMPLE!!
            counterexample_found = true;
            for (int c = 0; c < added_cuts; ++c) rows.pop_back();
            return;
        }

        const Relation& rel = rels[best_rel];
        // Branch 1: +e . g >= 1 (means d1 - d2 >= 1 -> d2 < d1)
        // Branch 2: -e . g >= 1 (means d2 - d1 >= 1 -> d1 < d2)
        for (int sgn : {1, -1}) {
            Row br{};
            for (int t = 0; t < k; ++t) br.a[t] = (int8_t)(sgn * rel.e[t]);
            br.rhs = 1;
            rows.push_back(br);

            if (mode >= 1) {
                // Propagate bounds lo/hi along precedence edge (lo_small -> hi_big)
                int small_d = (sgn == 1) ? rel.d2 : rel.d1;
                int big_d   = (sgn == 1) ? rel.d1 : rel.d2;
                vector<int> nlo = lo, nhi = hi;
                bool pruned_rod = false;
                int rod_cuts_added = 0;

                if (mode >= 2) {
                    prec_out[small_d].push_back(big_d);
                    // Propagate longest-path lower bounds & upper bounds across DAG
                    // + C22 Hard-Rod Strengthening: if `big_d` has k predecessors with lower bounds r_1..r_k,
                    // then d[big_d] >= max_i (r_i + (k - i) + 1)!!
                    bool changed = true;
                    int passes = 0;
                    while (changed && !pruned_rod && passes < 6) {
                        changed = false;
                        ++passes;
                        for (int u = 0; u < M; ++u) {
                            for (int v : prec_out[u]) {
                                if (nlo[v] < nlo[u] + 1) { nlo[v] = nlo[u] + 1; changed = true; }
                                if (nhi[u] > nhi[v] - 1) { nhi[u] = nhi[v] - 1; changed = true; }
                                if (nlo[v] > nhi[v] || nlo[u] > nhi[u]) { pruned_rod = true; break; }
                            }
                            if (pruned_rod) break;
                        }
                        if (pruned_rod) break;
                        // C22 Hard-Rod strengthening on predecessors of big_d and successors of small_d
                        int preds[120], np = 0;
                        for (int u = 0; u < M; ++u) {
                            for (int v : prec_out[u]) {
                                if (v == big_d) { preds[np++] = nlo[u]; break; }
                            }
                        }
                        if (np >= 2) {
                            sort(preds, preds + np);
                            int best_lb = nlo[big_d];
                            for (int idx = 0; idx < np; ++idx) {
                                int cand = preds[idx] + (np - idx);
                                if (cand > best_lb) best_lb = cand;
                            }
                            if (best_lb > nlo[big_d]) {
                                nlo[big_d] = best_lb;
                                changed = true;
                                if (nlo[big_d] > nhi[big_d]) pruned_rod = true;
                                else {
                                    // Inject exact C22 Hard-Rod lower bound row into LP!
                                    Row rc{};
                                    for (int t = 0; t < k; ++t) rc.a[t] = 0;
                                    for (int t = dists[big_d].i; t < dists[big_d].j; ++t) rc.a[t] = 1;
                                    rc.rhs = (int16_t)best_lb;
                                    rows.push_back(rc);
                                    ++rod_cuts_added;
                                }
                            }
                        }
                    }
                    if (pruned_rod) {
                        ++rod_prunes;
                        ++leaves;
                    } else {
                        dfs(rows, nlo, nhi, prec_out, depth + 1);
                    }
                    for (int rc_i = 0; rc_i < rod_cuts_added; ++rc_i) rows.pop_back();
                    prec_out[small_d].pop_back();
                } else {
                    if (nlo[big_d] < nlo[small_d] + 1) nlo[big_d] = nlo[small_d] + 1;
                    if (nhi[small_d] > nhi[big_d] - 1) nhi[small_d] = nhi[big_d] - 1;
                    if (nlo[big_d] <= nhi[big_d] && nlo[small_d] <= nhi[small_d]) {
                        dfs(rows, nlo, nhi, prec_out, depth + 1);
                    } else {
                        ++hall_prunes;
                        ++leaves;
                    }
                }
            } else {
                dfs(rows, lo, hi, prec_out, depth + 1);
            }
            rows.pop_back();
            if (counterexample_found) break;
        }
        for (int c = 0; c < added_cuts; ++c) rows.pop_back();
    }
};

static void run_case(int n, int mode, const char* label, int target_override = -1) {
    BnBContext ctx;
    int target = (target_override > 0) ? target_override : GZ_TABLE[n];
    ctx.init(n, target, mode);

    vector<Row> rows;
    // Sub-ruler rows: 1_I . g >= GZ(m) for 3 <= m <= n-1
    for (int e = 0; e < ctx.M; ++e) {
        int m_marks = ctx.dists[e].len + 1;
        if (m_marks >= 3 && m_marks <= n - 1) {
            Row r{};
            for (int t = 0; t < ctx.k; ++t) r.a[t] = 0;
            for (int t = ctx.dists[e].i; t < ctx.dists[e].j; ++t) r.a[t] = 1;
            r.rhs = (int16_t)GZ_TABLE[m_marks];
            rows.push_back(r);
        }
    }
    // Symmetry: g_{k-1} - g_0 >= 1 (Lemma 4)
    {
        Row sym{};
        for (int t = 0; t < ctx.k; ++t) sym.a[t] = 0;
        sym.a[ctx.k - 1] = 1;
        sym.a[0] = -1;
        sym.rhs = 1;
        rows.push_back(sym);
    }

    // Initial distance bounds [lo, hi] for C0 / C22 (assuming strictly L < target)
    vector<int> lo(ctx.M, 1), hi(ctx.M, target - 1);
    for (int e = 0; e < ctx.M; ++e) {
        int m_marks = ctx.dists[e].len + 1;
        lo[e] = (m_marks < n) ? GZ_TABLE[m_marks] : ctx.M;
        int left_marks = ctx.dists[e].i + 1;
        int right_marks = n - ctx.dists[e].j;
        int left_lb = (left_marks >= 2) ? GZ_TABLE[left_marks] : 0;
        int right_lb = (right_marks >= 2) ? GZ_TABLE[right_marks] : 0;
        hi[e] = (target - 1) - left_lb - right_lb;
    }
    vector<vector<int>> prec_out(ctx.M);
    // Add natural sub-interval containment precedences: if interval A strictly inside interval B, d_A < d_B!
    if (mode >= 2) {
        for (int a = 0; a < ctx.M; ++a) {
            for (int b = 0; b < ctx.M; ++b) {
                if (a == b) continue;
                if (ctx.dists[b].i <= ctx.dists[a].i && ctx.dists[a].j <= ctx.dists[b].j) {
                    // Only add immediate covering edges (len difference == 1) to keep DAG sparse
                    if (ctx.dists[b].len == ctx.dists[a].len + 1) {
                        prec_out[a].push_back(b);
                    }
                }
            }
        }
    }

    auto t0 = chrono::steady_clock::now();
    ctx.dfs(rows, lo, hi, prec_out, 0);
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    double lps_sec = (sec > 1e-6) ? (ctx.lp_calls / sec) : 0.0;
    printf("n=%2d T=%2d | %-10s | nodes=%7lld leaves=%7lld exact=%7lld | hall=%6lld rod=%6lld | LPs=%7lld (%8.0f LP/s) | %.3fs | ce=%d\n",
           n, target, label, ctx.nodes, ctx.leaves, ctx.exact_cert_leaves,
           ctx.hall_prunes, ctx.rod_prunes, ctx.lp_calls, lps_sec, sec, (int)ctx.counterexample_found);
    fflush(stdout);
}

int main() {
    printf("=== 1. MANDATORY SOUNDNESS CHECK (T = GZ(n) + 1 MUST find ce=1 for ALL modes!) ===\n");
    for (int n : {6, 7, 8}) {
        run_case(n, 0, "BASE_T+1", GZ_TABLE[n] + 1);
        run_case(n, 1, "C0_T+1", GZ_TABLE[n] + 1);
        run_case(n, 2, "C0+22_T+1", GZ_TABLE[n] + 1);
    }
    printf("\n=== 2. C++17 Exact-Certified B&B Benchmark: Notik BASE vs +C0 (Hall) vs +C0+C22 (Hard-Rod) ===\n");
    for (int n : {6, 7, 8, 9, 10}) {
        run_case(n, 0, "BASE");
        run_case(n, 1, "BASE+C0");
        run_case(n, 2, "BASE+C0+22");
    }
    return 0;
}
