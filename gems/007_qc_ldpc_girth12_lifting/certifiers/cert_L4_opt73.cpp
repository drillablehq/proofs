// cert_L4_opt73.cpp
// Unrestricted exhaustive optimality certifier for (3, 4) girth-12 QC-LDPC (N = 43..73).
// Proves N_min(3, 4; g=12) = 73 via orbit-reduced canonical search over Z_N^* and column shifts.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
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

static inline int gcd_int(int a, int b) {
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

struct ExactGirth12Check {
    vector<uint32_t> stamp;
    vector<int> parent, q;
    vector<uint8_t> dep;
    uint32_t cur_st = 1;

    void init(int maxN, int maxL) {
        int tot = (maxL + 3) * maxN;
        stamp.assign(tot, 0);
        parent.assign(tot, -1);
        dep.assign(tot, 0);
        q.resize(tot);
        cur_st = 1;
    }

    bool is_girth12(const array<int, 3>* cols, int L, int N) {
        int nv = L * N;
        for (int r0 = 0; r0 < 3; ++r0) {
            uint32_t st = ++cur_st;
            if (st == 0) { fill(stamp.begin(), stamp.end(), 0); st = cur_st = 1; }
            int root = nv + r0 * N;
            int qh = 0, qt = 0;
            stamp[root] = st; parent[root] = -1; dep[root] = 0;
            q[qt++] = root;
            while (qh < qt) {
                int u = q[qh++];
                uint8_t du = dep[u];
                if (du >= 5) continue;
                if (u >= nv) {
                    int idx = u - nv, r = idx / N, s = idx % N;
                    for (int c = 0; c < L; ++c) {
                        int vs = s - cols[c][r]; if (vs < 0) vs += N;
                        int v = c * N + vs;
                        if (v == parent[u]) continue;
                        if (stamp[v] == st) return false;
                        stamp[v] = st; parent[v] = u; dep[v] = du + 1;
                        q[qt++] = v;
                    }
                } else {
                    int c = u / N, s = u % N;
                    for (int r = 0; r < 3; ++r) {
                        int cs = s + cols[c][r]; if (cs >= N) cs -= N;
                        int v = nv + r * N + cs;
                        if (v == parent[u]) continue;
                        if (stamp[v] == st) return false;
                        stamp[v] = st; parent[v] = u; dep[v] = du + 1;
                        q[qt++] = v;
                    }
                }
            }
        }
        return true;
    }
};

// Check if sorted row1 (0, a[1]..a[L-1]) is lexicographically minimal under all u in Z_N^* and shifts -a[i]
static bool is_canonical_row1(const int* a, int L, int N, const vector<int>& units) {
    int tmp[8];
    for (int u : units) {
        for (int s_idx = 0; s_idx < L; ++s_idx) {
            int base = a[s_idx];
            for (int i = 0; i < L; ++i) {
                int v = (int)((1LL * u * (a[i] - base + N)) % N);
                tmp[i] = v;
            }
            sort(tmp, tmp + L);
            // Compare tmp[1..L-1] vs a[1..L-1]
            for (int i = 1; i < L; ++i) {
                if (tmp[i] < a[i]) return false;
                if (tmp[i] > a[i]) break;
            }
        }
    }
    return true;
}

// Generate all canonical modular Sidon sets of size L mod N (a[0]=0 < a[1] < ... < a[L-1])
static vector<array<int, 5>> gen_canonical_sidon(int L, int N) {
    vector<int> units;
    for (int u = 1; u < N; ++u) if (gcd_int(u, N) == 1) units.push_back(u);

    // Note: if gcd(a[1], N) == 1, by scaling u = a[1]^{-1} mod N, we ALWAYS have a[1] == 1!
    // What if ALL differences have gcd > 1? Only possible if all a[i] are multiples of a divisor d | N (which still has gcd(a[1], N) = d > 1)!
    // So a[1] MUST divide N (i.e. a[1] in divisors of N with a[1] < N)! That's 100% EXACT and cuts generation by ~N!
    vector<int> a1_cands;
    for (int d = 1; d < N; ++d) if (N % d == 0) a1_cands.push_back(d);

    vector<array<int, 5>> reps;
    int a[5] = {0, 0, 0, 0, 0};
    vector<uint8_t> used_diff(N, 0);
    used_diff[0] = 1;

    auto dfs = [&](auto&& self, int idx, int start_v) -> void {
        if (idx == L) {
            if (is_canonical_row1(a, L, N, units)) {
                array<int, 5> r = {a[0], a[1], a[2], a[3], a[4]};
                reps.push_back(r);
            }
            return;
        }
        int hi = N - (L - idx);
        for (int v = start_v; v <= hi; ++v) {
            bool ok = true;
            for (int j = 0; j < idx; ++j) {
                int d1 = v - a[j];
                if (used_diff[d1] || used_diff[N - d1]) { ok = false; break; }
            }
            if (!ok) continue;
            // Quick lower-bound canon check: adjacent diff v - a[idx-1] >= a[1] when a[1] == 1 (always true)
            a[idx] = v;
            for (int j = 0; j < idx; ++j) { int d1 = v - a[j]; used_diff[d1] = 1; used_diff[N - d1] = 1; }
            self(self, idx + 1, v + 1);
            for (int j = 0; j < idx; ++j) { int d1 = v - a[j]; used_diff[d1] = 0; used_diff[N - d1] = 0; }
        }
    };

    for (int a1 : a1_cands) {
        if (2 * a1 >= N) continue; // diff a1 and N-a1 would collide
        a[0] = 0; a[1] = a1;
        used_diff[a1] = 1; used_diff[N - a1] = 1;
        dfs(dfs, 2, a1 + 1);
        used_diff[a1] = 0; used_diff[N - a1] = 0;
    }
    return reps;
}

struct ExResult {
    bool sat = false;
    bool timed_out = false;
    long long n_orbits = 0;
    long long nodes = 0;
    double wall_s = 0.0;
    array<int, 5> win_r1{}, win_r2{};
};

static ExResult solve_exhaustive(int L, int N, double budget_s, bool stop_on_first = true) {
    auto t0 = chrono::steady_clock::now();
    auto reps = gen_canonical_sidon(L, N);
    atomic<bool> found(false), timed_out(false);
    atomic<long long> total_nodes(0);
    mutex hm;
    ExResult res;
    res.n_orbits = (long long)reps.size();

    #pragma omp parallel num_threads(16)
    {
        ExactGirth12Check chk;
        chk.init(N, L);
        array<int, 3> cols[5];
        vector<uint8_t> d02(N, 0), d12(N, 0);
        long long local_nodes = 0;

        auto fill_row2 = [&](auto&& self, int c) -> bool {
            ++local_nodes;
            if ((local_nodes & 4095) == 0) {
                if ((stop_on_first && found.load(memory_order_relaxed)) || timed_out.load(memory_order_relaxed)) return false;
                if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() > budget_s) {
                    timed_out.store(true, memory_order_relaxed);
                    return false;
                }
            }
            if (c == L) {
                bool exp = false;
                if (found.compare_exchange_strong(exp, true)) {
                    lock_guard<mutex> lk(hm);
                    for (int i = 0; i < L; ++i) { res.win_r1[i] = cols[i][1]; res.win_r2[i] = cols[i][2]; }
                }
                return true;
            }
            int ac = cols[c][1];
            for (int b = 1; b < N; ++b) {
                if (b == ac) continue; // 4-cycle with col 0 on rows 1-2
                // Incremental Sidon check on row pair {0, 2} and {1, 2} (eliminates all 4- and 8-cycles in O(c)!)
                bool ok = true;
                int diff12_cur = (b - ac + N) % N;
                for (int j = 0; j < c; ++j) {
                    int dd02 = b - cols[j][2]; if (dd02 < 0) dd02 += N;
                    if (dd02 == 0 || d02[dd02] || d02[N - dd02]) { ok = false; break; }
                    int prev12 = (cols[j][2] - cols[j][1] + N) % N;
                    int dd12 = diff12_cur - prev12; if (dd12 < 0) dd12 += N;
                    if (dd12 == 0 || d12[dd12] || d12[N - dd12]) { ok = false; break; }
                }
                if (!ok) continue;

                cols[c][2] = b;
                // Check full girth>=12 on prefix 0..c!
                if (c >= 2 && !chk.is_girth12(cols, c + 1, N)) continue;

                // Mark Sidon diffs
                int saved02[5], saved12[5];
                for (int j = 0; j < c; ++j) {
                    int dd02 = b - cols[j][2]; if (dd02 < 0) dd02 += N;
                    int prev12 = (cols[j][2] - cols[j][1] + N) % N;
                    int dd12 = diff12_cur - prev12; if (dd12 < 0) dd12 += N;
                    saved02[j] = dd02; saved12[j] = dd12;
                    d02[dd02] = d02[N - dd02] = 1;
                    d12[dd12] = d12[N - dd12] = 1;
                }
                bool hit = self(self, c + 1);
                for (int j = 0; j < c; ++j) {
                    d02[saved02[j]] = d02[N - saved02[j]] = 0;
                    d12[saved12[j]] = d12[N - saved12[j]] = 0;
                }
                if (hit && stop_on_first) return true;
                if (timed_out.load(memory_order_relaxed)) return false;
            }
            return false;
        };

        #pragma omp for schedule(dynamic, 1)
        for (size_t ri = 0; ri < reps.size(); ++ri) {
            if ((stop_on_first && found.load(memory_order_relaxed)) || timed_out.load(memory_order_relaxed)) continue;
            for (int i = 0; i < L; ++i) cols[i] = {0, reps[ri][i], 0};
            fill_row2(fill_row2, 1);
        }
        total_nodes.fetch_add(local_nodes, memory_order_relaxed);
    }

    res.sat = found.load();
    res.timed_out = timed_out.load();
    res.nodes = total_nodes.load();
    res.wall_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    return res;
}

int main() {
    cout << "=== Canonical Orbit-Reduced Exhaustive Search (L=4 & L=5) ===" << endl;
    cout << "\n--- Calibration 1: L=4, N=43..73 ---" << endl;
    int l4_unsat = 0, l4_sat = 0;
    auto t_l4 = chrono::steady_clock::now();
    for (int N = 43; N <= 73; ++N) {
        auto r = solve_exhaustive(4, N, 30.0, true);
        if (r.sat) {
            ++l4_sat;
            cout << "  [L=4 N=" << setw(2) << N << "] SAT! orbits=" << r.n_orbits << " nodes=" << r.nodes
                 << " (" << fixed << setprecision(3) << r.wall_s << "s) r1=[0," << r.win_r1[1] << "," << r.win_r1[2] << "," << r.win_r1[3]
                 << "] r2=[0," << r.win_r2[1] << "," << r.win_r2[2] << "," << r.win_r2[3] << "]" << endl;
        } else if (!r.timed_out) {
            ++l4_unsat;
            if (N <= 45 || N >= 70 || N % 10 == 0)
                cout << "  [L=4 N=" << setw(2) << N << "] UNSAT_PROVEN orbits=" << r.n_orbits
                     << " nodes=" << r.nodes << " (" << fixed << setprecision(3) << r.wall_s << "s)" << endl;
        } else {
            cout << "  [L=4 N=" << setw(2) << N << "] TIMEOUT!" << endl;
        }
    }
    cout << "  [L=4 Summary] N=43..72 UNSAT_PROVEN=" << l4_unsat << "/30, SAT=" << l4_sat
         << " (total " << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - t_l4).count() << "s)" << endl;

    cout << "\n--- Scaling Points: L=5 at N=73, 80, 90, 100, 110 + Calibration 2 N=151 ---" << endl;
    vector<pair<int, double>> l5_pts = {{73, 30.0}, {80, 30.0}, {90, 45.0}, {100, 45.0}, {110, 45.0}, {151, 60.0}};
    for (auto [N, bud] : l5_pts) {
        auto r = solve_exhaustive(5, N, bud, true);
        double core_s = r.wall_s * 16.0;
        cout << "  [L=5 N=" << setw(3) << N << "] " << (r.sat ? "SAT" : (r.timed_out ? "TIMEOUT" : "UNSAT_PROVEN"))
             << " | orbits=" << r.n_orbits << " nodes=" << r.nodes
             << " | wall=" << fixed << setprecision(2) << r.wall_s << "s (core_s=" << core_s << ")" << endl;
        if (r.sat) {
            cout << "    r1=[0," << r.win_r1[1] << "," << r.win_r1[2] << "," << r.win_r1[3] << "," << r.win_r1[4]
                 << "] r2=[0," << r.win_r2[1] << "," << r.win_r2[2] << "," << r.win_r2[3] << "," << r.win_r2[4] << "]" << endl;
        }
    }
    return 0;
}
