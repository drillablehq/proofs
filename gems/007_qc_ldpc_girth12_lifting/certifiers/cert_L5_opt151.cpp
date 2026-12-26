// cert_L5_opt151.cpp
// Unrestricted exhaustive optimality certifier for (3, 5) girth-12 QC-LDPC (N = 73..151).
// Proves N_min(3, 5; g=12) = 151 via S_3 x Z_N^* pairwise-difference canonicalization + 2-core peeling + bitset join.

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

struct ExactGirth12Check {
    vector<uint32_t> stamp;
    vector<int> parent, q;
    vector<uint8_t> dep;
    uint32_t cur_st = 1;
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

static int verify_VA(const array<array<int, 3>, 5>& cols, int N) {
    int L = 5, nv = L * N, nc = 3 * N, tot = nv + nc, global_best = 14;
    #pragma omp parallel num_threads(16)
    {
        vector<int> dist(tot, -1), parent(tot, -1), q, touched;
        int local_best = 14;
        #pragma omp for schedule(dynamic, 16)
        for (int root = 0; root < tot; ++root) {
            if (local_best <= 4) continue;
            q.clear(); touched.clear(); dist[root] = 0; parent[root] = -1;
            q.push_back(root); touched.push_back(root);
            for (size_t h = 0; h < q.size(); ++h) {
                int u = q[h], du = dist[u];
                if (2 * du >= local_best || du >= 6) continue;
                if (u < nv) {
                    int c = u / N, s = u % N;
                    for (int r = 0; r < 3; ++r) {
                        int v = nv + r * N + ((s + cols[c][r]) % N);
                        if (v == parent[u]) continue;
                        if (dist[v] != -1) local_best = min(local_best, du + dist[v] + 1);
                        else { dist[v] = du + 1; parent[v] = u; q.push_back(v); touched.push_back(v); }
                    }
                } else {
                    int idx = u - nv, r = idx / N, s = idx % N;
                    for (int c = 0; c < L; ++c) {
                        int v = c * N + ((s - cols[c][r] + N) % N);
                        if (v == parent[u]) continue;
                        if (dist[v] != -1) local_best = min(local_best, du + dist[v] + 1);
                        else { dist[v] = du + 1; parent[v] = u; q.push_back(v); touched.push_back(v); }
                    }
                }
            }
            for (int x : touched) { dist[x] = -1; parent[x] = -1; }
        }
        #pragma omp critical
        { global_best = min(global_best, local_best); }
    }
    return global_best;
}

struct GeneralPropagator {
    vector<uint32_t> ban01, ban02, ban12;
    uint32_t st = 1;
    struct CNode { int s; uint8_t r; uint8_t lc; };
    vector<CNode> cur, nxt;
    void init(int maxN) {
        ban01.assign(maxN + 1, 0); ban02.assign(maxN + 1, 0); ban12.assign(maxN + 1, 0);
        st = 1; cur.reserve(8192); nxt.reserve(8192);
    }
    void compute_bans(const array<int, 3>* cols, int k, int N) {
        if (++st == 0) {
            fill(ban01.begin(), ban01.end(), 0);
            fill(ban02.begin(), ban02.end(), 0);
            fill(ban12.begin(), ban12.end(), 0);
            st = 1;
        }
        ban01[0] = ban02[0] = ban12[0] = st;
        for (int c = 0; c < k; ++c) {
            ban01[cols[c][1]] = st;
            ban02[cols[c][2]] = st;
            int d12 = cols[c][2] - cols[c][1]; if (d12 < 0) d12 += N;
            ban12[d12] = st;
        }
        for (int r0 = 0; r0 <= 1; ++r0) {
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
                            if (r0 == 0 && rn == 1) ban01[cs] = st;
                            else if (r0 == 0 && rn == 2) ban02[cs] = st;
                            else if (r0 == 1 && rn == 2) ban12[cs] = st;
                            if (step < 4) nxt.push_back({cs, (uint8_t)rn, (uint8_t)c});
                        }
                    }
                }
                if (step < 4) cur.swap(nxt);
            }
        }
    }
    inline bool a_ok(int a) const { return ban01[a] != st; }
    inline bool b_ok(int a, int b, int N) const {
        if (ban02[b] == st) return false;
        int d = b - a; if (d < 0) d += N;
        return ban12[d] != st;
    }
};

struct CanonTable {
    int N = 0;
    vector<int> K, anchors;
    void build(int N_) {
        N = N_;
        vector<int> units;
        for (int u = 1; u < N; ++u) if (std::gcd(u, N) == 1) units.push_back(u);
        K.assign(N * N, 0);
        #pragma omp parallel for schedule(static) num_threads(16)
        for (int x = 0; x < N; ++x) {
            for (int y = 0; y < N; ++y) {
                int best = N * N;
                int nx = (N - x) % N, ny = (N - y) % N;
                int yx = (y - x + N) % N, xy = (x - y + N) % N;
                int pairs[6][2] = {{x, y}, {y, x}, {nx, yx}, {yx, nx}, {ny, xy}, {xy, ny}};
                for (int p = 0; p < 6; ++p) {
                    int dx = pairs[p][0], dy = pairs[p][1];
                    for (int u : units) {
                        int key = ((dx * u) % N) * N + ((dy * u) % N);
                        if (key < best) best = key;
                    }
                }
                K[x * N + y] = best;
            }
        }
        anchors.clear();
        ExactGirth12Check chk; chk.init(N, 2);
        for (int x = 1; x < N; ++x) {
            for (int y = 1; y < N; ++y) {
                if (x == y) continue;
                int key = x * N + y;
                if (K[key] == key) {
                    array<int, 3> c2[2] = {{0, 0, 0}, {0, x, y}};
                    if (chk.is_girth12(c2, 2, N)) anchors.push_back(key);
                }
            }
        }
    }
    inline int key_diff(int x1, int y1, int x2, int y2) const {
        int dx = x1 - x2; if (dx < 0) dx += N;
        int dy = y1 - y2; if (dy < 0) dy += N;
        return K[dx * N + dy];
    }
};

static bool solve_N(int N, array<array<int, 3>, 5>& witness, int& anc_done, int& anc_tot, uint64_t& tot_tris, double& wall_s) {
    auto t0 = chrono::steady_clock::now();
    CanonTable ct; ct.build(N);
    anc_tot = (int)ct.anchors.size();
    anc_done = 0;
    tot_tris = 0;
    atomic<bool> fnd(false);
    mutex wm;

    for (size_t ai = 0; ai < ct.anchors.size(); ++ai) {
        if (fnd.load()) break;
        int akey = ct.anchors[ai];
        int ax = akey / N, ay = akey % N;

        vector<pair<int, int>> verts;
        {
            GeneralPropagator p2; p2.init(N);
            ExactGirth12Check chk; chk.init(N, 3);
            array<int, 3> c3[3] = {{0, 0, 0}, {0, ax, ay}, {0, 0, 0}};
            p2.compute_bans(c3, 2, N);
            for (int x = 1; x < N; ++x) {
                if (!p2.a_ok(x)) continue;
                for (int y = 1; y < N; ++y) {
                    if (!p2.b_ok(x, y, N)) continue;
                    if (ct.K[x * N + y] < akey) continue;
                    if (ct.key_diff(x, y, ax, ay) < akey) continue;
                    c3[2] = {0, x, y};
                    if (chk.is_girth12(c3, 3, N)) verts.push_back({x, y});
                }
            }
        }
        int V = (int)verts.size();
        if (V < 3) { ++anc_done; continue; }

        int W = (V + 63) >> 6;
        vector<uint64_t> adj((size_t)V * W, 0ULL);
        vector<int> deg(V, 0);

        #pragma omp parallel num_threads(16)
        {
            GeneralPropagator p3; p3.init(N);
            ExactGirth12Check chk; chk.init(N, 4);
            array<int, 3> c4[4];
            c4[0] = {0, 0, 0}; c4[1] = {0, ax, ay};
            #pragma omp for schedule(dynamic, 16)
            for (int i = 0; i < V; ++i) {
                int xi = verts[i].first, yi = verts[i].second;
                c4[2] = {0, xi, yi};
                p3.compute_bans(c4, 3, N);
                uint64_t* row = &adj[(size_t)i * W];
                for (int j = i + 1; j < V; ++j) {
                    int xj = verts[j].first, yj = verts[j].second;
                    if (!p3.a_ok(xj) || !p3.b_ok(xj, yj, N)) continue;
                    if (ct.key_diff(xj, yj, xi, yi) < akey) continue;
                    c4[3] = {0, xj, yj};
                    if (chk.is_girth12(c4, 4, N)) row[j >> 6] |= (1ULL << (j & 63));
                }
            }
        }

        for (int i = 0; i < V; ++i) {
            const uint64_t* row = &adj[(size_t)i * W];
            for (int w = i >> 6; w < W; ++w) {
                uint64_t m = row[w];
                while (m) {
                    int j = (w << 6) | __builtin_ctzll(m);
                    ++deg[i]; ++deg[j]; m &= m - 1;
                }
            }
        }
        vector<uint8_t> alive(V, 1);
        vector<uint64_t> alive_mask(W, 0ULL);
        for (int i = 0; i < V; ++i) alive_mask[i >> 6] |= (1ULL << (i & 63));
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < V; ++i) {
                if (alive[i] && deg[i] < 2) {
                    alive[i] = 0; alive_mask[i >> 6] &= ~(1ULL << (i & 63)); changed = true;
                }
            }
            if (changed) {
                fill(deg.begin(), deg.end(), 0);
                for (int i = 0; i < V; ++i) {
                    if (!alive[i]) continue;
                    uint64_t* row = &adj[(size_t)i * W];
                    for (int w = i >> 6; w < W; ++w) {
                        row[w] &= alive_mask[w];
                        uint64_t m = row[w];
                        while (m) {
                            int j = (w << 6) | __builtin_ctzll(m);
                            ++deg[i]; ++deg[j]; m &= m - 1;
                        }
                    }
                }
            }
        }

        atomic<uint64_t> a_tris(0);
        #pragma omp parallel num_threads(16)
        {
            ExactGirth12Check chk; chk.init(N, 5);
            array<int, 3> c5[5];
            c5[0] = {0, 0, 0}; c5[1] = {0, ax, ay};
            uint64_t lt = 0;
            #pragma omp for schedule(dynamic, 8)
            for (int i = 0; i < V; ++i) {
                if (!alive[i] || fnd.load(memory_order_relaxed)) continue;
                c5[2] = {0, verts[i].first, verts[i].second};
                const uint64_t* row_i = &adj[(size_t)i * W];
                for (int wj = i >> 6; wj < W; ++wj) {
                    uint64_t mj = row_i[wj];
                    while (mj) {
                        int j = (wj << 6) | __builtin_ctzll(mj);
                        mj &= mj - 1;
                        c5[3] = {0, verts[j].first, verts[j].second};
                        const uint64_t* row_j = &adj[(size_t)j * W];
                        for (int wk = j >> 6; wk < W; ++wk) {
                            uint64_t mk = row_i[wk] & row_j[wk];
                            while (mk) {
                                int k = (wk << 6) | __builtin_ctzll(mk);
                                mk &= mk - 1;
                                ++lt;
                                c5[4] = {0, verts[k].first, verts[k].second};
                                if (chk.is_girth12(c5, 5, N)) {
                                    bool exp = false;
                                    if (fnd.compare_exchange_strong(exp, true)) {
                                        lock_guard<mutex> lk(wm);
                                        for (int c = 0; c < 5; ++c) witness[c] = c5[c];
                                    }
                                    break;
                                }
                            }
                            if (fnd.load(memory_order_relaxed)) break;
                        }
                        if (fnd.load(memory_order_relaxed)) break;
                    }
                    if (fnd.load(memory_order_relaxed)) break;
                }
            }
            a_tris.fetch_add(lt, memory_order_relaxed);
        }
        tot_tris += a_tris.load();
        ++anc_done;
    }

    wall_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    return fnd.load();
}

int main() {
    cout << "=== FULL UNRESTRICTED EXACT SWEEP: (3, 5) Girth-12 for ALL N = 73 .. 151 ===" << endl;
    auto tall = chrono::steady_clock::now();
    int unsat_cnt = 0;
    vector<int> sat_Ns;
    for (int N = 73; N <= 151; ++N) {
        array<array<int, 3>, 5> wit{};
        int ad = 0, at = 0; uint64_t tris = 0; double ws = 0.0;
        bool sat = solve_N(N, wit, ad, at, tris, ws);
        if (sat) {
            int ga = verify_VA(wit, N);
            sat_Ns.push_back(N);
            cout << "  *** SAT N=" << setw(3) << N << " | VA=" << ga
                 << " | anc=" << ad << "/" << at << " | tris=" << tris
                 << " | wall=" << fixed << setprecision(3) << ws << "s ***" << endl;
            cout << "      row1: ["; for (int c=0;c<5;++c) cout << (c?",":"") << wit[c][1];
            cout << "]\n      row2: ["; for (int c=0;c<5;++c) cout << (c?",":"") << wit[c][2]; cout << "]" << endl;
        } else {
            ++unsat_cnt;
            cout << "  UNSAT N=" << setw(3) << N << " | anc=" << setw(3) << ad << "/" << setw(3) << at
                 << " | tris=" << setw(10) << tris << " | wall=" << fixed << setprecision(3) << ws << "s" << endl;
        }
    }
    cout << "\n=== COMPLETE: total=" << fixed << setprecision(2)
         << chrono::duration<double>(chrono::steady_clock::now() - tall).count()
         << "s | UNSAT_count=" << unsat_cnt << " | SAT_Ns=[";
    for (size_t i = 0; i < sat_Ns.size(); ++i) cout << (i ? "," : "") << sat_Ns[i];
    cout << "] ===" << endl;
    return 0;
}
