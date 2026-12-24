// factor_sampler.cpp -- exact recursion and unbiased sampling of R(d) on small complete graphs.
//
// R(d) = number of ordered partitions of E(K_N) into regular factors of degrees d_1..d_r.
// Exact mode  : full recursion over all factors (small N only).
// Sample mode : unbiased estimator prod_i Z_{d_i}(G_{i-1}) along a random greedy path
//               (each step removes a uniform d_i-factor of the current graph); E = R exactly.
// Z_d(G) is computed exactly by a DP over vertices (remaining demands packed 4 bits/vertex),
// using Z_d(G) = Z_{j-d}(G) for a j-regular G (smaller demand).
//
// Output: log R, log Phi(d), sum u(d_i)/N, delta = log R - log Phi - sum u/N, N*delta.
// Usage : factor_sampler <seed> <paths> <N> d1 d2 ... (paths = 0 -> exact recursion)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <random>
#include <functional>
using namespace std;
typedef long double LD;
typedef uint64_t U64;

int N;
vector<uint32_t> adj;          // current graph
vector<unordered_map<U64, LD>> memo;
mt19937_64 rng;

static inline int getd(U64 key, int w) { return (key >> (4 * w)) & 15; }

// count completions from vertex v with remaining demands in key (vertices < v have demand 0)
LD count(int v, U64 key);

void enumT(int v, U64 key, const vector<int>& cand, int idx, int need, U64 nk, LD& acc) {
    if (need == 0) { acc += count(v + 1, nk); return; }
    if ((int)cand.size() - idx < need) return;
    int w = cand[idx];
    enumT(v, key, cand, idx + 1, need - 1, nk - ((U64)1 << (4 * w)), acc);
    enumT(v, key, cand, idx + 1, need, nk, acc);
}

LD count(int v, U64 key) {
    if (v == N) return key == 0 ? 1.0L : 0.0L;
    auto it = memo[v].find(key);
    if (it != memo[v].end()) return it->second;
    int need = getd(key, v);
    vector<int> cand;
    for (int w = v + 1; w < N; ++w) if (((adj[v] >> w) & 1) && getd(key, w) > 0) cand.push_back(w);
    LD acc = 0;
    U64 nk = key & ~((U64)15 << (4 * v));
    if ((int)cand.size() >= need) enumT(v, key, cand, 0, need, nk, acc);
    memo[v][key] = acc;
    return acc;
}

// sample: walk the DP choosing subsets proportionally; returns edge list of the factor
void sampleT(int v, U64 key, vector<pair<int,int>>& edges) {
    if (v == N) return;
    int need = getd(key, v);
    vector<int> cand;
    for (int w = v + 1; w < N; ++w) if (((adj[v] >> w) & 1) && getd(key, w) > 0) cand.push_back(w);
    U64 base = key & ~((U64)15 << (4 * v));
    // enumerate subsets of size need, collect weights
    vector<pair<U64, LD>> opts; vector<vector<int>> sets;
    vector<int> cur;
    function<void(int,int,U64)> rec = [&](int idx, int nd, U64 nk) {
        if (nd == 0) { LD c = count(v + 1, nk); if (c > 0) { opts.push_back({nk, c}); sets.push_back(cur); } return; }
        if ((int)cand.size() - idx < nd) return;
        cur.push_back(cand[idx]); rec(idx + 1, nd - 1, nk - ((U64)1 << (4 * cand[idx]))); cur.pop_back();
        rec(idx + 1, nd, nk);
    };
    rec(0, need, base);
    LD tot = 0; for (auto& o : opts) tot += o.second;
    uniform_real_distribution<double> U(0.0, 1.0);
    LD r = (LD)U(rng) * tot, s = 0; size_t pick = opts.size() - 1;
    for (size_t i = 0; i < opts.size(); ++i) { s += opts[i].second; if (r < s) { pick = i; break; } }
    for (int w : sets[pick]) edges.push_back({v, w});
    sampleT(v + 1, opts[pick].first, edges);
}

int degreeOf(const vector<uint32_t>& g) { return __builtin_popcount(g[0]); }

LD Zfac(int d, vector<pair<int,int>>* sample) {
    int j = degreeOf(adj);
    int dd = min(d, j - d);
    memo.assign(N, unordered_map<U64, LD>());
    U64 key = 0; for (int v = 0; v < N; ++v) key |= (U64)dd << (4 * v);
    LD z = count(0, key);
    if (sample && z > 0) {
        vector<pair<int,int>> e; sampleT(0, key, e);
        if (dd == d) *sample = e;
        else { // complement inside G
            vector<uint32_t> h(N, 0); for (auto& p : e) { h[p.first] |= 1u << p.second; h[p.second] |= 1u << p.first; }
            sample->clear();
            for (int v = 0; v < N; ++v) for (int w = v + 1; w < N; ++w) if (((adj[v] >> w) & 1) && !((h[v] >> w) & 1)) sample->push_back({v, w});
        }
    }
    return z;
}

// exact recursion: enumerate all factors explicitly (small cases only)
vector<int> degs;
LD exactR(int i) {
    if (i == (int)degs.size()) return 1.0L;
    if (i == (int)degs.size() - 1) return 1.0L; // remaining graph is exactly the last factor
    // enumerate all d-factors of adj via DP walk
    int d = degs[i]; int j = degreeOf(adj); int dd = min(d, j - d);
    memo.assign(N, unordered_map<U64, LD>());
    U64 key = 0; for (int v = 0; v < N; ++v) key |= (U64)dd << (4 * v);
    vector<vector<pair<int,int>>> all;
    vector<pair<int,int>> cur;
    function<void(int,U64)> walk = [&](int v, U64 k) {
        if (v == N) { if (k == 0) all.push_back(cur); return; }
        int need = getd(k, v);
        vector<int> cand;
        for (int w = v + 1; w < N; ++w) if (((adj[v] >> w) & 1) && getd(k, w) > 0) cand.push_back(w);
        U64 base = k & ~((U64)15 << (4 * v));
        function<void(int,int,U64)> rec = [&](int idx, int nd, U64 nk) {
            if (nd == 0) { if (count(v + 1, nk) > 0) walk(v + 1, nk); return; }
            if ((int)cand.size() - idx < nd) return;
            cur.push_back({v, cand[idx]}); rec(idx + 1, nd - 1, nk - ((U64)1 << (4 * cand[idx]))); cur.pop_back();
            rec(idx + 1, nd, nk);
        };
        rec(0, need, base);
    };
    walk(0, key);
    LD tot = 0;
    vector<uint32_t> save = adj;
    for (auto& e : all) {
        // e is a dd-factor; the removed factor is e (dd==d) or its complement in G
        vector<uint32_t> h(N, 0); for (auto& p : e) { h[p.first] |= 1u << p.second; h[p.second] |= 1u << p.first; }
        adj = save;
        for (int v = 0; v < N; ++v) adj[v] = (dd == d) ? (save[v] & ~h[v]) : h[v];
        tot += exactR(i + 1);
    }
    adj = save;
    return tot;
}

LD logW(int s) { return (LD)N * (lgammal(s + 1.0L) - 0.5L * s * logl((LD)s)); }

int main(int argc, char** argv) {
    if (argc < 5) { fprintf(stderr, "usage: factor_sampler seed paths N d1 d2 ...\n"); return 1; }
    U64 seed = strtoull(argv[1], 0, 10); long paths = atol(argv[2]); N = atoi(argv[3]);
    for (int i = 4; i < argc; ++i) degs.push_back(atoi(argv[i]));
    int sum = 0; for (int d : degs) { sum += d; if ((N * d) % 2) { fprintf(stderr, "parity\n"); return 1; } }
    if (sum != N - 1) { fprintf(stderr, "sum != N-1\n"); return 1; }
    rng.seed(seed);
    vector<uint32_t> full(N); for (int v = 0; v < N; ++v) full[v] = ((1u << N) - 1) & ~(1u << v);
    LD c = sqrtl(2.0L) * expl(0.25L);
    LD logPhi = (degs.size() - 1) * logl(c) + logW(N - 1);
    LD su = 0; for (int d : degs) { logPhi -= logW(d); su += -0.25L + 1.0L / (12.0L * d); }
    su /= N;
    LD logR, se = 0;
    if (paths == 0) { adj = full; logR = logl(exactR(0)); }
    else {
        // log-sum-exp accumulation of estimator values
        vector<LD> vals; vals.reserve(paths);
        for (long t = 0; t < paths; ++t) {
            adj = full; LD lv = 0; bool ok = true;
            for (size_t i = 0; i + 1 < degs.size(); ++i) {
                vector<pair<int,int>> e; LD z = Zfac(degs[i], &e);
                if (z <= 0) { ok = false; break; }
                lv += logl(z);
                for (auto& p : e) { adj[p.first] &= ~(1u << p.second); adj[p.second] &= ~(1u << p.first); }
            }
            vals.push_back(ok ? lv : -INFINITY);
        }
        LD mx = -INFINITY; for (LD v : vals) if (v > mx) mx = v;
        LD s1 = 0, s2 = 0; for (LD v : vals) { LD x = expl(v - mx); s1 += x; s2 += x * x; }
        LD mean = s1 / paths, var = s2 / paths - mean * mean;
        logR = mx + logl(mean);
        se = sqrtl(var / paths) / mean;   // standard error of log R (delta method)
    }
    LD delta = logR - logPhi - su;
    printf("N=%d degs=", N); for (size_t i = 0; i < degs.size(); ++i) printf("%s%d", i ? "," : "", degs[i]);
    printf("  logR=%.6Lf  logPhi=%.6Lf  corr=%.5Lf  delta=%.5Lf  se=%.5Lf  N*delta=%.3Lf\n",
           logR, logPhi, su, delta, se, N * delta);
    return 0;
}
