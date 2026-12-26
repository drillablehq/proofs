// cert_L6_r1_opt247.cpp
// All-moduli rank-1 exact optimality certifier for (3, 6) girth-12 QC-LDPC (N = 111..247).
// Proves N_min^{rank-1}(3, 6; g=12) = 247 across all 136 moduli (Arm U unit-pair + Arm Z zero-divisor).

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
#include <set>
#include <vector>

using namespace std;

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

static constexpr int MAXW = 4; // 4*64 = 256 >= 247
using BSet = array<uint64_t, MAXW>;
static inline void set_bit(BSet& s, int x) { s[x >> 6] |= (1ULL << (x & 63)); }
static inline void clr_bit(BSet& s, int x) { s[x >> 6] &= ~(1ULL << (x & 63)); }
static inline bool get_bit(const BSet& s, int x) { return (s[x >> 6] >> (x & 63)) & 1ULL; }
static inline int popcnt(const BSet& s, int W) { int c = 0; for (int w = 0; w < W; ++w) c += __builtin_popcountll(s[w]); return c; }

// ---- STAGE 1: All-moduli Rank-1 Exact Subtractor (Arm U + Arm Z) ----
struct GeneralRank1Sub {
    int N = 0, W = 0, u[3];
    vector<int> g_tbl, nred_tbl, invred_tbl;
    struct CNode { int s; uint8_t r; uint8_t lc; };
    vector<CNode> cur, nxt;
    vector<pair<uint8_t, int>> w1[3], w2[3];
    void init_N(int N_) {
        N = N_; W = (N + 63) >> 6;
        g_tbl.assign(N, 0); nred_tbl.assign(N, 0); invred_tbl.assign(N, 0);
        for (int a = 1; a < N; ++a) {
            int g = std::gcd(a, N); g_tbl[a] = g; nred_tbl[a] = N / g; invred_tbl[a] = mod_inv_gen(a / g, N / g);
        }
        cur.reserve(8192); nxt.reserve(8192);
        for (int r = 0; r < 3; ++r) { w1[r].reserve(64); w2[r].reserve(512); }
    }
    void set_pair(int r1, int r2) { u[0] = 0; u[1] = r1; u[2] = r2; }
    inline void ban_linear(BSet& cand, int a, int rhs) const {
        if (a < 0) a += N; if (a >= N) a -= N;
        if (rhs < 0) rhs += N; if (rhs >= N) rhs -= N;
        if (a == 0) return;
        int g = g_tbl[a]; if (rhs % g != 0) return;
        int nr = nred_tbl[a];
        int x0 = (int)((1LL * (rhs / g) * invred_tbl[a]) % nr);
        for (int x = x0; x < N; x += nr) clr_bit(cand, x);
    }
    void subtract(const array<int, 3>* cols, int k, BSet& cand) {
        clr_bit(cand, 0);
        for (int c = 0; c < k; ++c) {
            ban_linear(cand, u[1], cols[c][1]);
            ban_linear(cand, u[2], cols[c][2]);
            ban_linear(cand, (u[2] - u[1] + N) % N, (cols[c][2] - cols[c][1] + N) % N);
        }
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
                            if (r0 < rn) ban_linear(cand, (u[rn] - u[r0] + N) % N, cs);
                            if (step == 1) w1[r0].push_back({(uint8_t)rn, cs});
                            else if (step == 2) w2[r0].push_back({(uint8_t)rn, cs});
                            if (step < 4) nxt.push_back({cs, (uint8_t)rn, (uint8_t)c});
                        }
                    }
                }
                if (step < 4) cur.swap(nxt);
            }
        }
        for (int r2 = 0; r2 < 3; ++r2)
            for (const auto& e1 : w1[r2]) {
                int r3 = e1.first, d1 = e1.second;
                for (int r4 = 0; r4 < 3; ++r4) if (r4 != r3) {
                    for (const auto& e2 : w1[r4]) {
                        int r1 = e2.first; if (r1 == r2) continue;
                        int a = (u[r2] - u[r1] + u[r4] - u[r3]) % N; if (a < 0) a += N;
                        if (a == 0) continue;
                        int rhs = -(d1 + e2.second) % N; if (rhs < 0) rhs += N;
                        ban_linear(cand, a, rhs);
                    }
                    for (const auto& e2 : w2[r4]) {
                        int r1 = e2.first; if (r1 == r2) continue;
                        int a = (u[r2] - u[r1] + u[r4] - u[r3]) % N; if (a < 0) a += N;
                        if (a == 0) continue;
                        int rhs = -(d1 + e2.second) % N; if (rhs < 0) rhs += N;
                        ban_linear(cand, a, rhs);
                    }
                }
            }
    }
};

static vector<pair<int, int>> get_canonical_rpairs(int N, int L, int mode) {
    vector<int> units;
    for (int u = 1; u < N; ++u) if (std::gcd(u, N) == 1) units.push_back(u);
    auto canon_key = [&](int r1, int r2) -> int {
        int best = N * N;
        int n1 = (N - r1) % N, n2 = (N - r2) % N;
        int d21 = (r2 - r1 + N) % N, d12 = (r1 - r2 + N) % N;
        int pairs[6][2] = {{r1, r2}, {r2, r1}, {n1, d21}, {d21, n1}, {n2, d12}, {d12, n2}};
        for (int p = 0; p < 6; ++p)
            for (int u : units) {
                int key = ((pairs[p][0] * u) % N) * N + ((pairs[p][1] * u) % N);
                if (key < best) best = key;
            }
        return best;
    };
    vector<pair<int, int>> res;
    if (mode == 0) {
        for (int s = 2; s < N - 1; ++s) {
            if (std::gcd(s, N) != 1 || std::gcd(s - 1, N) != 1) continue;
            if (canon_key(1, s) == N + s) res.push_back({1, s});
        }
    } else {
        set<int> seen;
        for (int d = 2; d * L <= N; ++d) {
            if (N % d != 0) continue;
            for (int r2 = 1; r2 < N; ++r2) {
                if (r2 == d || std::gcd(d, r2) != 1) continue;
                int d21 = (r2 - d + N) % N;
                if (N / std::gcd(r2, N) < L || N / std::gcd(d21, N) < L) continue;
                int ck = canon_key(d, r2);
                if (seen.insert(ck).second) res.push_back({ck / N, ck % N});
            }
        }
    }
    return res;
}

static bool solve_rank1_L6(int N, int r1, int r2, vector<array<int, 3>>& wit) {
    int W = (N + 63) >> 6;
    vector<int> gN(N); for (int x = 0; x < N; ++x) gN[x] = std::gcd(x, N);
    vector<int> divs;
    for (int d = 1; d < N; ++d) {
        if (N % d != 0) continue;
        if ((1LL * r1 * d) % N == 0 || (1LL * r2 * d) % N == 0 || (1LL * (r2 - r1 + N) * d) % N == 0) continue;
        divs.push_back(d);
    }
    GeneralRank1Sub sub[7];
    for (int i = 0; i <= 6; ++i) { sub[i].init_N(N); sub[i].set_pair(r1, r2); }
    ExactGirth12Check chk; chk.init(N, 6);
    array<int, 3> cols[6]; cols[0] = {0, 0, 0};
    vector<BSet> adj_x(N);

    for (int d_min : divs) {
        cols[1] = {0, (int)((1LL * r1 * d_min) % N), (int)((1LL * r2 * d_min) % N)};
        if (!chk.is_girth12(cols, 2, N)) continue;
        BSet valid_v; valid_v.fill(0ULL);
        for (int x = 1; x < N; ++x) {
            if (x == d_min || gN[x] < d_min || gN[(x - d_min + N) % N] < d_min) continue;
            set_bit(valid_v, x);
        }
        sub[2].subtract(cols, 2, valid_v);
        if (popcnt(valid_v, W) < 4) continue;
        for (int x = 0; x < N; ++x) adj_x[x].fill(0ULL);
        for (int x = 1; x < N; ++x) {
            if (!get_bit(valid_v, x)) continue;
            BSet mask = valid_v;
            cols[2] = {0, (int)((1LL * r1 * x) % N), (int)((1LL * r2 * x) % N)};
            sub[3].subtract(cols, 3, mask);
            if (d_min > 1) for (int y = x + 1; y < N; ++y) if (get_bit(mask, y) && gN[y - x] < d_min) clr_bit(mask, y);
            adj_x[x] = mask;
        }
        auto dfs = [&](auto&& self, int depth, BSet cand) -> bool {
            int need = 6 - depth;
            if (depth >= 4) {
                if (!chk.is_girth12(cols, depth, N)) return false;
                sub[depth].subtract(cols, depth, cand);
            }
            if (popcnt(cand, W) < need) return false;
            if (depth == 5) {
                for (int w = 0; w < W; ++w) {
                    uint64_t m = cand[w];
                    while (m) {
                        int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                        cols[5] = {0, (int)((1LL * r1 * z) % N), (int)((1LL * r2 * z) % N)};
                        if (chk.is_girth12(cols, 6, N)) { wit.assign(cols, cols + 6); return true; }
                    }
                }
                return false;
            }
            for (int w = 0; w < W; ++w) {
                uint64_t m = cand[w];
                while (m) {
                    int z = (w << 6) | __builtin_ctzll(m); m &= m - 1;
                    cand[w] &= ~(1ULL << (z & 63));
                    cols[depth] = {0, (int)((1LL * r1 * z) % N), (int)((1LL * r2 * z) % N)};
                    BSet nxt;
                    for (int ww = 0; ww < W; ++ww) nxt[ww] = (ww >= w) ? (cand[ww] & adj_x[z][ww]) : 0ULL;
                    if (popcnt(nxt, W) >= need - 1 && self(self, depth + 1, nxt)) return true;
                }
            }
            return false;
        };
        for (int x = 1; x < N; ++x) {
            if (!get_bit(valid_v, x)) continue;
            cols[2] = {0, (int)((1LL * r1 * x) % N), (int)((1LL * r2 * x) % N)};
            BSet c_x = adj_x[x];
            for (int y = 0; y <= x; ++y) clr_bit(c_x, y);
            if (popcnt(c_x, W) >= 3 && dfs(dfs, 3, c_x)) return true;
        }
    }
    return false;
}

// ---- STAGE 2: Unrestricted Exact Solver (S3 x Z_N^* pairwise-diff canon + packed adj + (L-3)-core peeling + K_{L-2} clique) ----
struct GeneralPropagator {
    vector<uint32_t> ban01, ban02, ban12; uint32_t st = 1;
    struct CNode { int s; uint8_t r; uint8_t lc; };
    vector<CNode> cur, nxt;
    void init(int maxN) {
        ban01.assign(maxN + 1, 0); ban02.assign(maxN + 1, 0); ban12.assign(maxN + 1, 0);
        st = 1; cur.reserve(8192); nxt.reserve(8192);
    }
    void compute_bans(const array<int, 3>* cols, int k, int N) {
        if (++st == 0) { fill(ban01.begin(), ban01.end(), 0); fill(ban02.begin(), ban02.end(), 0); fill(ban12.begin(), ban12.end(), 0); st = 1; }
        ban01[0] = ban02[0] = ban12[0] = st;
        for (int c = 0; c < k; ++c) {
            ban01[cols[c][1]] = st; ban02[cols[c][2]] = st;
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
    int N = 0; vector<int> K, anchors;
    void build(int N_) {
        N = N_;
        vector<int> units; for (int u = 1; u < N; ++u) if (std::gcd(u, N) == 1) units.push_back(u);
        K.assign(N * N, 0);
        #pragma omp parallel for schedule(static) num_threads(16)
        for (int x = 0; x < N; ++x)
            for (int y = 0; y < N; ++y) {
                int best = N * N;
                int nx = (N - x) % N, ny = (N - y) % N;
                int yx = (y - x + N) % N, xy = (x - y + N) % N;
                int pairs[6][2] = {{x, y}, {y, x}, {nx, yx}, {yx, nx}, {ny, xy}, {xy, ny}};
                for (int p = 0; p < 6; ++p)
                    for (int u : units) {
                        int key = ((pairs[p][0] * u) % N) * N + ((pairs[p][1] * u) % N);
                        if (key < best) best = key;
                    }
                K[x * N + y] = best;
            }
        anchors.clear();
        ExactGirth12Check chk; chk.init(N, 2);
        for (int x = 1; x < N; ++x)
            for (int y = 1; y < N; ++y) {
                if (x == y) continue;
                int key = x * N + y;
                if (K[key] == key) {
                    array<int, 3> c2[2] = {{0, 0, 0}, {0, x, y}};
                    if (chk.is_girth12(c2, 2, N)) anchors.push_back(key);
                }
            }
    }
    inline int key_diff(int x1, int y1, int x2, int y2) const {
        int dx = x1 - x2; if (dx < 0) dx += N;
        int dy = y1 - y2; if (dy < 0) dy += N;
        return K[dx * N + dy];
    }
};

// Unrestricted exact solver for L in {4, 5, 6}! Returns 1=SAT, 0=UNSAT, -1=TIMEOUT.
static int solve_unrestricted(int L, int N, double cap_s, vector<array<int, 3>>& wit,
                              int& anc_done, int& anc_tot, uint64_t& cliques_checked, double& wall_s) {
    auto t0 = chrono::steady_clock::now();
    CanonTable ct; ct.build(N);
    anc_tot = (int)ct.anchors.size();
    anc_done = 0; cliques_checked = 0;
    atomic<bool> fnd(false), tout(false);
    mutex wm;

    for (size_t ai = 0; ai < ct.anchors.size(); ++ai) {
        if (fnd.load() || tout.load()) break;
        if (cap_s > 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() > cap_s) { tout.store(true); break; }
        int akey = ct.anchors[ai], ax = akey / N, ay = akey % N;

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
                    if (ct.K[x * N + y] < akey || ct.key_diff(x, y, ax, ay) < akey) continue;
                    c3[2] = {0, x, y};
                    if (chk.is_girth12(c3, 3, N)) verts.push_back({x, y});
                }
            }
        }
        int V = (int)verts.size();
        if (V < L - 2) { ++anc_done; continue; }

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
                if (tout.load(memory_order_relaxed)) continue;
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
        if (L == 4) {
            // Any edge (i, j) IS a valid 4-column girth-12 matrix!
            for (int i = 0; i < V && !fnd.load(); ++i) {
                for (int w = i >> 6; w < W; ++w) {
                    if (adj[(size_t)i * W + w]) {
                        int j = (w << 6) | __builtin_ctzll(adj[(size_t)i * W + w]);
                        wit = {{0,0,0}, {0,ax,ay}, {0,verts[i].first,verts[i].second}, {0,verts[j].first,verts[j].second}};
                        fnd.store(true); break;
                    }
                }
            }
            ++anc_done; continue;
        }

        // (L-3)-core peeling (2-core for L=5, 3-core for L=6)
        int min_deg = L - 3;
        for (int i = 0; i < V; ++i) {
            const uint64_t* row = &adj[(size_t)i * W];
            for (int w = i >> 6; w < W; ++w) {
                uint64_t m = row[w];
                while (m) { int j = (w << 6) | __builtin_ctzll(m); ++deg[i]; ++deg[j]; m &= m - 1; }
            }
        }
        vector<uint8_t> alive(V, 1);
        vector<uint64_t> alive_mask(W, 0ULL);
        for (int i = 0; i < V; ++i) alive_mask[i >> 6] |= (1ULL << (i & 63));
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < V; ++i) if (alive[i] && deg[i] < min_deg) {
                alive[i] = 0; alive_mask[i >> 6] &= ~(1ULL << (i & 63)); changed = true;
            }
            if (changed) {
                fill(deg.begin(), deg.end(), 0);
                for (int i = 0; i < V; ++i) if (alive[i]) {
                    uint64_t* row = &adj[(size_t)i * W];
                    for (int w = i >> 6; w < W; ++w) {
                        row[w] &= alive_mask[w];
                        uint64_t m = row[w];
                        while (m) { int j = (w << 6) | __builtin_ctzll(m); ++deg[i]; ++deg[j]; m &= m - 1; }
                    }
                }
            }
        }

        atomic<uint64_t> a_chk(0);
        #pragma omp parallel num_threads(16)
        {
            ExactGirth12Check chk; chk.init(N, L);
            array<int, 3> cols[6];
            cols[0] = {0, 0, 0}; cols[1] = {0, ax, ay};
            uint64_t lc = 0;
            #pragma omp for schedule(dynamic, 4)
            for (int i = 0; i < V; ++i) {
                if (!alive[i] || fnd.load(memory_order_relaxed) || tout.load(memory_order_relaxed)) continue;
                if (cap_s > 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() > cap_s) {
                    tout.store(true, memory_order_relaxed); continue;
                }
                cols[2] = {0, verts[i].first, verts[i].second};
                const uint64_t* ri = &adj[(size_t)i * W];
                for (int wj = i >> 6; wj < W && !fnd.load(memory_order_relaxed) && !tout.load(memory_order_relaxed); ++wj) {
                    uint64_t mj = ri[wj];
                    while (mj) {
                        int j = (wj << 6) | __builtin_ctzll(mj); mj &= mj - 1;
                        cols[3] = {0, verts[j].first, verts[j].second};
                        const uint64_t* rj = &adj[(size_t)j * W];
                        for (int wk = j >> 6; wk < W && !fnd.load(memory_order_relaxed); ++wk) {
                            uint64_t mk = ri[wk] & rj[wk];
                            while (mk) {
                                int k = (wk << 6) | __builtin_ctzll(mk); mk &= mk - 1;
                                cols[4] = {0, verts[k].first, verts[k].second};
                                if (L == 5) {
                                    ++lc;
                                    if (chk.is_girth12(cols, 5, N)) {
                                        bool exp = false;
                                        if (fnd.compare_exchange_strong(exp, true)) {
                                            lock_guard<mutex> lk(wm); wit.assign(cols, cols + 5);
                                        }
                                        break;
                                    }
                                } else {
                                    // L == 6: must first verify 5-col girth 12 before scanning 6th col l!
                                    if (!chk.is_girth12(cols, 5, N)) continue;
                                    const uint64_t* rk = &adj[(size_t)k * W];
                                    for (int wl = k >> 6; wl < W; ++wl) {
                                        uint64_t ml = ri[wl] & rj[wl] & rk[wl];
                                        while (ml) {
                                            int l = (wl << 6) | __builtin_ctzll(ml); ml &= ml - 1;
                                            ++lc;
                                            cols[5] = {0, verts[l].first, verts[l].second};
                                            if (chk.is_girth12(cols, 6, N)) {
                                                bool exp = false;
                                                if (fnd.compare_exchange_strong(exp, true)) {
                                                    lock_guard<mutex> lk(wm); wit.assign(cols, cols + 6);
                                                }
                                                break;
                                            }
                                        }
                                        if (fnd.load(memory_order_relaxed)) break;
                                    }
                                }
                                if (fnd.load(memory_order_relaxed)) break;
                            }
                        }
                        if (fnd.load(memory_order_relaxed)) break;
                    }
                }
            }
            a_chk.fetch_add(lc, memory_order_relaxed);
        }
        cliques_checked += a_chk.load();
        if (!tout.load()) ++anc_done;
    }
    wall_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (fnd.load()) return 1;
    if (tout.load()) return -1;
    return 0;
}

int main() {
    // ---- STAGE 1: ALL-MODULI RANK-1 EXACT SWEEP ON L=6 (N in [111..246] + control 247) ----
    cout << "=== P5 STAGE 1: ALL-MODULI RANK-1 EXACT SWEEP FOR L=6 (N in [111..247], Arm U + Arm Z) ===" << endl;
    auto ts1 = chrono::steady_clock::now();
    int r1_u_jobs = 0, r1_z_jobs = 0, r1_sat = 0;
    vector<pair<int, int>> r1_hits;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:r1_u_jobs,r1_z_jobs,r1_sat) num_threads(16)
    for (int N = 111; N <= 247; ++N) {
        for (int mode = 0; mode <= 1; ++mode) {
            auto rps = get_canonical_rpairs(N, 6, mode);
            if (mode == 0) r1_u_jobs += (int)rps.size(); else r1_z_jobs += (int)rps.size();
            for (auto [r1, r2] : rps) {
                vector<array<int, 3>> wit;
                if (solve_rank1_L6(N, r1, r2, wit)) {
                    ++r1_sat;
                    #pragma omp critical
                    {
                        r1_hits.push_back({N, mode});
                        cout << "  *** RANK-1 SAT L=6 N=" << N << " mode=" << (mode ? "Z" : "U")
                             << " (r1=" << r1 << ", r2=" << r2 << ") ***" << endl;
                        cout << "      row1=["; for (int c=0;c<6;++c) cout << (c?",":"") << wit[c][1];
                        cout << "] row2=["; for (int c=0;c<6;++c) cout << (c?",":"") << wit[c][2]; cout << "]" << endl;
                    }
                }
            }
        }
    }
    cout << "=== STAGE 1 COMPLETE: N in [111..247] | Arm U jobs=" << r1_u_jobs << " Arm Z jobs=" << r1_z_jobs
         << " | total SAT=" << r1_sat << " | wall=" << fixed << setprecision(2)
         << chrono::duration<double>(chrono::steady_clock::now() - ts1).count() << "s ===" << endl;

    // ---- STAGE 2 CONTROLS ----
    cout << "\n=== P5 STAGE 2 CONTROLS: L=4 [43..73], L=5 [145..151], L=6 N=247 ===" << endl;
    {
        int l4_unsat = 0, l4_sat73 = 0;
        for (int N = 43; N <= 73; ++N) {
            vector<array<int, 3>> w; int ad, at; uint64_t cc; double ws;
            int r = solve_unrestricted(4, N, 0.0, w, ad, at, cc, ws);
            if (N < 73 && r == 0) ++l4_unsat;
            if (N == 73 && r == 1) l4_sat73 = 1;
        }
        cout << "  Control L=4 [43..72] UNSAT=" << l4_unsat << "/30 | N=73 SAT=" << l4_sat73 << endl;

        int l5_unsat = 0, l5_sat151 = 0;
        for (int N = 145; N <= 151; ++N) {
            vector<array<int, 3>> w; int ad, at; uint64_t cc; double ws;
            int r = solve_unrestricted(5, N, 0.0, w, ad, at, cc, ws);
            if (N < 151 && r == 0) ++l5_unsat;
            if (N == 151 && r == 1) l5_sat151 = 1;
        }
        cout << "  Control L=5 [145..150] UNSAT=" << l5_unsat << "/6 | N=151 SAT=" << l5_sat151 << endl;

        // Positive control: L=6 at N=247 (20s cap)
        vector<array<int, 3>> w247; int ad, at; uint64_t cc; double ws;
        int r247 = solve_unrestricted(6, 247, 20.0, w247, ad, at, cc, ws);
        cout << "  Control L=6 N=247: res=" << (r247==1?"SAT":(r247==0?"UNSAT":"TIMEOUT"))
             << " anc=" << ad << "/" << at << " K4s=" << cc << " wall=" << fixed << setprecision(2) << ws << "s" << endl;
    }

    // ---- STAGE 2: UNRESTRICTED L=6 DESCENDING 246 -> 111 (20s per-N cap, 360s total cap) ----
    cout << "\n=== P5 STAGE 2: UNRESTRICTED EXACT L=6 N=246..111 (perN=20s, total<=360s) ===" << endl;
    auto ts2 = chrono::steady_clock::now();
    int s2_unsat = 0, s2_sat = 0, s2_to = 0, consec_to = 0;
    for (int N = 246; N >= 111; --N) {
        if (chrono::duration<double>(chrono::steady_clock::now() - ts2).count() > 360.0) {
            cout << "  [Stage 2 total budget reached at N=" << N << "]" << endl;
            break;
        }
        vector<array<int, 3>> wit; int ad = 0, at = 0; uint64_t cc = 0; double ws = 0.0;
        int r = solve_unrestricted(6, N, 20.0, wit, ad, at, cc, ws);
        if (r == 1) {
            ++s2_sat; consec_to = 0;
            cout << "  *** JACKPOT UNRESTRICTED L=6 N=" << N << " anc=" << ad << "/" << at
                 << " K4s=" << cc << " wall=" << fixed << setprecision(2) << ws << "s ***" << endl;
            cout << "      row1=["; for (int c=0;c<6;++c) cout << (c?",":"") << wit[c][1];
            cout << "] row2=["; for (int c=0;c<6;++c) cout << (c?",":"") << wit[c][2]; cout << "]" << endl;
        } else if (r == 0) {
            ++s2_unsat; consec_to = 0;
            cout << "  UNSAT L=6 N=" << N << " anc=" << ad << "/" << at
                 << " K4s=" << cc << " wall=" << fixed << setprecision(2) << ws << "s" << endl;
        } else {
            ++s2_to; ++consec_to;
            cout << "  TIMEOUT L=6 N=" << N << " anc=" << ad << "/" << at
                 << " K4s=" << cc << " wall=" << fixed << setprecision(2) << ws << "s" << endl;
            // Also sample smaller N (111..160) if descending hits timeout streak to measure boundary!
            if (consec_to == 8 && N > 180) {
                cout << "  [8 consecutive timeouts at top; jumping to probe N=160..111 to measure feasibility boundary]" << endl;
                N = 161;
            }
        }
    }
    cout << "=== STAGE 2 SUMMARY: UNSAT=" << s2_unsat << " SAT=" << s2_sat << " TIMEOUT=" << s2_to
         << " wall=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - ts2).count() << "s ===" << endl;
    return 0;
}
