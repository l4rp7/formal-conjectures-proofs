#include <bits/stdc++.h>
using namespace std;

// Independent Exact 0-1 Sorting Verifier (proves all 2^N inputs sort)
// + Exact 3-Valued Beta-Integral Cluster-Merging AVGSWAPS Certifier
// + Independent 2,000,000-sample Monte Carlo cross-check.

static long double C_nk[70][70];
void init_binom() {
    for (int n = 0; n < 70; n++) {
        C_nk[n][0] = C_nk[n][n] = 1.0L;
        for (int k = 1; k < n; k++) C_nk[n][k] = C_nk[n-1][k-1] + C_nk[n-1][k];
    }
}

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct BinMap {
    vector<uint64_t> keys; vector<long double> vals; vector<uint8_t> used;
    size_t mask = 0, sz = 0;
    void init(size_t h) { size_t c = 16; while (c < h*2) c <<= 1; keys.assign(c,0); vals.assign(c,0); used.assign(c,0); mask=c-1; sz=0; }
    void rehash(size_t nc) { auto ok=move(keys); auto ov=move(vals); auto ou=move(used); keys.assign(nc,0); vals.assign(nc,0); used.assign(nc,0); mask=nc-1; sz=0; for(size_t i=0;i<ou.size();i++) if(ou[i]) add(ok[i],ov[i]); }
    inline void add(uint64_t k, long double w) {
        if ((sz+1)*10 >= (mask+1)*7) rehash((mask+1)*2);
        size_t idx = splitmix64(k) & mask;
        while (used[idx]) { if (keys[idx]==k) { vals[idx]+=w; return; } idx=(idx+1)&mask; }
        used[idx]=1; keys[idx]=k; vals[idx]=w; sz++;
    }
};

struct TernKey { uint64_t hi; uint8_t pos; };
struct TernMap {
    vector<TernKey> keys; vector<long double> vals; vector<uint8_t> used;
    size_t mask = 0, sz = 0;
    void init(size_t h) { size_t c = 16; while (c < h*2) c <<= 1; keys.assign(c,{0,0}); vals.assign(c,0); used.assign(c,0); mask=c-1; sz=0; }
    void rehash(size_t nc) { auto ok=move(keys); auto ov=move(vals); auto ou=move(used); keys.assign(nc,{0,0}); vals.assign(nc,0); used.assign(nc,0); mask=nc-1; sz=0; for(size_t i=0;i<ou.size();i++) if(ou[i]) add(ok[i].hi,ok[i].pos,ov[i]); }
    inline void add(uint64_t hi, uint8_t pos, long double w) {
        if ((sz+1)*10 >= (mask+1)*7) rehash((mask+1)*2);
        size_t idx = splitmix64(hi ^ (uint64_t(pos)*0x9e3779b97f4a7c15ULL)) & mask;
        while (used[idx]) { if (keys[idx].hi==hi && keys[idx].pos==pos) { vals[idx]+=w; return; } idx=(idx+1)&mask; }
        used[idx]=1; keys[idx]={hi,pos}; vals[idx]=w; sz++;
    }
};

struct Cluster { int size=0; vector<pair<uint64_t,long double>> bin; vector<tuple<uint64_t,uint8_t,long double>> tern; };

int main() {
    init_binom();
    int N, L;
    while (cin >> N >> L) {
        vector<pair<int,int>> net(L);
        bool std_ok = true;
        int wd[64] = {0}, max_d = 0;
        for (int i = 0; i < L; i++) {
            cin >> net[i].first >> net[i].second;
            int a = net[i].first, b = net[i].second;
            if (a < 0 || b >= N || a >= b) std_ok = false;
            int nd = max(wd[a], wd[b]) + 1;
            wd[a] = wd[b] = nd;
            max_d = max(max_d, nd);
        }
        vector<int> last_w(N, -1), indeg(L, 0);
        vector<vector<int>> adj(L);
        for (int t = 0; t < L; t++) {
            int a = net[t].first, b = net[t].second;
            if (last_w[a] != -1) { adj[last_w[a]].push_back(t); indeg[t]++; }
            if (last_w[b] != -1 && last_w[b] != last_w[a]) { adj[last_w[b]].push_back(t); indeg[t]++; }
            last_w[a] = t; last_w[b] = t;
        }
        vector<Cluster> cl(N); vector<int> wcl(N); vector<uint64_t> cw(N);
        for (int i = 0; i < N; i++) {
            wcl[i] = i; cw[i] = 1ULL << i; cl[i].size = 1;
            cl[i].bin = {{0ULL, 1.0L}, {1ULL << i, 1.0L}};
            cl[i].tern = {{0ULL, (uint8_t)i, 1.0L}};
        }
        vector<int> ready;
        for (int t = 0; t < L; t++) if (indeg[t] == 0) ready.push_back(t);
        long double avg = 0.0L;
        int done = 0;
        while (done < L) {
            int cidx = -1; size_t best = SIZE_MAX;
            for (int i = 0; i < (int)ready.size(); i++) {
                int t = ready[i], c1 = wcl[net[t].first], c2 = wcl[net[t].second];
                if (c1 == c2 && cl[c1].tern.size() < best) { cidx = i; best = cl[c1].tern.size(); }
            }
            if (cidx != -1) {
                int t = ready[cidx]; ready[cidx] = ready.back(); ready.pop_back();
                int cid = wcl[net[t].first], a = net[t].first, b = net[t].second;
                uint64_t ba = 1ULL<<a, bb = 1ULL<<b; int c = cl[cid].size;
                TernMap tm; tm.init(max<size_t>(16, cl[cid].tern.size()));
                for (auto& [hi, pos, w] : cl[cid].tern) {
                    bool ha = (hi&ba)!=0, hb = (hi&bb)!=0, ma = (pos==a), mb = (pos==b);
                    if (ha && mb) avg += w / (c * C_nk[c-1][c-1-__builtin_popcountll(hi)]);
                    uint64_t nhi = hi; uint8_t npos = pos;
                    if (ha && !hb) { nhi = (hi&~ba)|bb; if (mb) npos = a; }
                    else if (ma && !hb && !mb) npos = b;
                    tm.add(nhi, npos, w);
                }
                cl[cid].tern.clear(); for (size_t i=0;i<tm.used.size();i++) if(tm.used[i]) cl[cid].tern.emplace_back(tm.keys[i].hi, tm.keys[i].pos, tm.vals[i]);
                BinMap bm; bm.init(max<size_t>(16, cl[cid].bin.size()));
                for (auto& [m, w] : cl[cid].bin) bm.add(((m&ba)&&!(m&bb))?((m&~ba)|bb):m, w);
                cl[cid].bin.clear(); for (size_t i=0;i<bm.used.size();i++) if(bm.used[i]) cl[cid].bin.emplace_back(bm.keys[i], bm.vals[i]);
                done++; for (int nxt : adj[t]) if (--indeg[nxt]==0) ready.push_back(nxt);
                continue;
            }
            for (int i = 0; i < (int)ready.size(); i++) {
                int t = ready[i], c1 = wcl[net[t].first], c2 = wcl[net[t].second];
                size_t est = cl[c1].tern.size()*cl[c2].bin.size() + cl[c1].bin.size()*cl[c2].tern.size();
                if (est < best) { cidx = i; best = est; }
            }
            int t = ready[cidx]; ready[cidx] = ready.back(); ready.pop_back();
            int a = net[t].first, b = net[t].second, c1 = wcl[a], c2 = wcl[b];
            int ns = cl[c1].size + cl[c2].size; uint64_t ba = 1ULL<<a, bb = 1ULL<<b;
            TernMap tm; tm.init(max<size_t>(16, best/2+16));
            for (auto& [hi1, pos1, w1] : cl[c1].tern) {
                bool ha=(hi1&ba)!=0, ma=(pos1==a);
                for (auto& [m2, w2] : cl[c2].bin) {
                    bool hb=(m2&bb)!=0; uint64_t hi=hi1|m2; uint8_t npos=pos1;
                    if (ha && !hb) hi=(hi&~ba)|bb; else if (ma && !hb) npos=b;
                    tm.add(hi, npos, w1*w2);
                }
            }
            for (auto& [m1, w1] : cl[c1].bin) {
                bool ha=(m1&ba)!=0;
                for (auto& [hi2, pos2, w2] : cl[c2].tern) {
                    bool hb=(hi2&bb)!=0, mb=(pos2==b); uint64_t hi=m1|hi2; long double w=w1*w2;
                    if (ha && mb) avg += w / (ns * C_nk[ns-1][ns-1-__builtin_popcountll(hi)]);
                    uint8_t npos=pos2;
                    if (ha && !hb) { hi=(hi&~ba)|bb; if (mb) npos=a; }
                    tm.add(hi, npos, w);
                }
            }
            BinMap bm; bm.init(max<size_t>(16, cl[c1].bin.size()*cl[c2].bin.size()/2+16));
            for (auto& [m1, w1] : cl[c1].bin) {
                bool ha=(m1&ba)!=0;
                for (auto& [m2, w2] : cl[c2].bin) {
                    uint64_t m=m1|m2; if (ha && !(m2&bb)) m=(m&~ba)|bb; bm.add(m, w1*w2);
                }
            }
            cl[c1].size=ns;
            cl[c1].tern.clear(); for (size_t i=0;i<tm.used.size();i++) if(tm.used[i]) cl[c1].tern.emplace_back(tm.keys[i].hi, tm.keys[i].pos, tm.vals[i]);
            cl[c1].bin.clear(); for (size_t i=0;i<bm.used.size();i++) if(bm.used[i]) cl[c1].bin.emplace_back(bm.keys[i], bm.vals[i]);
            cl[c2].bin.clear(); cl[c2].tern.clear(); cl[c2].size=0;
            uint64_t wm=cw[c2]; cw[c1]|=wm; cw[c2]=0; while(wm){int w=__builtin_ctzll(wm); wcl[w]=c1; wm&=wm-1;}
            done++; for (int nxt : adj[t]) if (--indeg[nxt]==0) ready.push_back(nxt);
        }
        int alive = 0, root = -1;
        for (int i = 0; i < N; i++) if (cl[i].size > 0) { alive++; root = i; }
        bool sorted_ok = (alive == 1 && cl[root].size == N && (int)cl[root].bin.size() == N + 1);
        long double sum_w = 0.0L;
        if (sorted_ok) {
            for (auto& [m, w] : cl[root].bin) {
                sum_w += w;
                for (int i = 0; i < N - 1; i++) {
                    if (((m >> i) & 1ULL) && !((m >> (i + 1)) & 1ULL)) sorted_ok = false;
                }
            }
        }
        mt19937_64 rng(123456789ULL + N);
        int SAMPLES = 2000000;
        long long tot_sw = 0;
        double sum_sq = 0.0;
        uint8_t arr[64];
        for (int s = 0; s < SAMPLES; s++) {
            for (int i = 0; i < N; i++) arr[i] = i;
            for (int i = N - 1; i > 0; i--) swap(arr[i], arr[rng() % (i + 1)]);
            int sw = 0;
            for (int t = 0; t < L; t++) {
                int a = net[t].first, b = net[t].second;
                if (arr[a] > arr[b]) { swap(arr[a], arr[b]); sw++; }
            }
            for (int i = 0; i < N; i++) if (arr[i] != i) sorted_ok = false;
            tot_sw += sw;
            sum_sq += (double)sw * sw;
        }
        double mc_mean = (double)tot_sw / SAMPLES;
        double mc_var = (sum_sq / SAMPLES) - mc_mean * mc_mean;
        double mc_se = sqrt(max(0.0, mc_var) / SAMPLES);
        double z_score = fabs((double)avg - mc_mean) / max(1e-9, mc_se);

        cout << fixed << setprecision(8)
             << "VERIF N=" << N << " L=" << L << " D=" << max_d
             << " std_ok=" << std_ok << " sorted_2N_ok=" << sorted_ok
             << " exact_avg=" << (double)avg << " mc_2M=" << mc_mean
             << " mc_se=" << setprecision(5) << mc_se << " z=" << setprecision(2) << z_score
             << " sum_w_match=" << (fabs(log2((double)sum_w) - N) < 1e-9) << "\n" << flush;
    }
}
