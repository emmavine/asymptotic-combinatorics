// Exact number R(d_1,...,d_r) of ordered partitions of E(K_N) into spanning regular factors of degrees d_1..d_r.
// Usage: count_factorizations N a_1 ... a_m      (a_i = degrees that are tracked)
//   If a_1+...+a_m = N-1 all factors are tracked.  If the sum is smaller, the rest is ONE more factor
//   of degree N-1-sum (the complement of the union of the tracked ones); it need not be tracked.
// Method: eliminate the vertices one at a time.  State = multiset, over the remaining vertices, of the residual
// demands (one number per tracked colour).  All arithmetic is exact (unsigned 128-bit integers, overflow checked).
// What makes it fast:
//  1. states are identified up to permutations of colours of equal degree, NOT by trying all permutations but by
//     sorting the colours of a group by an invariant 64-bit signature (ties only cost duplicate states, never errors);
//  2. any remaining vertex may be eliminated: we take the one with the most concentrated residual demand
//     (largest sum of log k!), which has the fewest possibilities;
//  3. 8 threads, hash tables split into shards.
// Build: g++ -O2 -std=c++17 -static -pthread -o count_factorizations count_factorizations.cpp
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <numeric>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
typedef unsigned __int128 u128; typedef unsigned long long u64;
static int N, m; static vector<int> a; static bool rest;
static vector<vector<int>> cls; static map<vector<int>,int> idx;      // residual vectors <-> codes (9 bits)
static vector<vector<int>> dn; static vector<vector<u64>> sg; static vector<double> conc;
static vector<vector<int>> ptab; static unordered_map<int,int> pid; static u64 bin[20][20];
static atomic<bool> overflow_flag(false);
static u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Hash{size_t operator()(const u128&k)const{return mix((u64)k*0x9E3779B97F4A7C15ULL^(u64)(k>>64));}};
typedef unordered_map<u128,u128,Hash> Map; static const int SH=64, TH=8;
static u128 mul(u128 x,u64 y){u128 r; if(__builtin_mul_overflow(x,(u128)y,&r)) overflow_flag=true; return r;}
static void add(u128&x,u128 y){ if(__builtin_add_overflow(x,y,&x)) overflow_flag=true; }
static u128 canon(const int*v,int n){
  u64 s[8]; int p[8]; for(int t=0;t<m;t++){s[t]=0;p[t]=t;for(int i=0;i<n;i++)s[t]+=sg[v[i]][t];}
  for(int x=0;x<m;){int y=x;while(y<m&&a[y]==a[x])y++; sort(p+x,p+y,[&](int u,int w){return s[u]<s[w];}); x=y;}
  int code=0; for(int t=0;t<m;t++)code=code*8+p[t];
  const vector<int>&T=ptab[pid.at(code)]; int b[16]; for(int i=0;i<n;i++)b[i]=T[v[i]]; sort(b,b+n);
  u128 k=0; for(int i=0;i<n;i++)k=(k<<9)|(u128)b[i]; return k; }
struct Worker{ vector<Map> out; int g[16],mu[16],ng,need[8],buf[16]; Worker():out(SH){}
  void emit(int nb,u128 w){ for(int q=0;q<m;q++) if(need[q]) return; u128 k=canon(buf,nb); add(out[Hash()(k)%SH][k],w); }
  void go(int gi,int t,int left,int nb,u128 w){           // distribute the vertices of class g[gi] among the colours
    if(gi==ng){emit(nb,w);return;} int c=g[gi];
    if(t==m){ if(left&&!rest) return; for(int z=0;z<left;z++)buf[nb+z]=c; go(gi+1,0,gi+1<ng?mu[gi+1]:0,nb+left,w); return; }
    int mx=cls[c][t]?min(left,need[t]):0;
    for(int k=0;k<=mx;k++){ need[t]-=k; for(int z=0;z<k;z++)buf[nb+z]=dn[c][t]; go(gi,t+1,left-k,nb+k,mul(w,bin[left][k])); need[t]+=k; } } };
int main(int argc,char**argv){
  if(argc<3) return puts("usage: count_factorizations N a_1 ... a_m"),1;
  N=atoi(argv[1]); for(int i=2;i<argc;i++)a.push_back(atoi(argv[i])); sort(a.begin(),a.end()); m=a.size();
  int S=accumulate(a.begin(),a.end(),0), D=N-1; if(S>D||N>14||m>8) return puts("bad list"),1; rest=S<D;
  vector<int> all=a; if(rest)all.push_back(D-S); for(int x:all) if(N*x%2) return puts("parity: R=0"),0;
  for(int i=0;i<20;i++){bin[i][0]=1;for(int j=1;j<=i;j++)bin[i][j]=bin[i-1][j-1]+(j<i?bin[i-1][j]:0);}
  vector<int> v(m); function<void(int)> en=[&](int t){if(t==m){idx[v]=cls.size();cls.push_back(v);return;}for(int k=0;k<=a[t];k++){v[t]=k;en(t+1);}v[t]=0;}; en(0);
  if(cls.size()>511) return puts("too many residual vectors (limit 511): leave the largest factor untracked"),1;
  size_t nc=cls.size(); dn.assign(nc,vector<int>(m,-1)); sg.assign(nc,vector<u64>(m)); conc.assign(nc,0);
  for(size_t c=0;c<nc;c++){ vector<int> s=cls[c]; for(int x=0;x<m;){int y=x;while(y<m&&a[y]==a[x])y++;sort(s.begin()+x,s.begin()+y);x=y;}
    u64 h=7;for(int x:s)h=mix(h*31+x+1); int used=0; for(int t=0;t<m;t++){sg[c][t]=mix(h*131+cls[c][t]*977); used+=cls[c][t]; if(cls[c][t]){auto w=cls[c];w[t]--;dn[c][t]=idx[w];} conc[c]+=lgamma(cls[c][t]+1.0);} if(rest)conc[c]-=used; }
  vector<int> p(m); iota(p.begin(),p.end(),0);
  do{ bool ok=true;for(int t=0;t<m;t++)if(a[p[t]]!=a[t])ok=false; if(!ok)continue; int code=0;for(int t=0;t<m;t++)code=code*8+p[t];
    vector<int> T(nc); for(size_t c=0;c<nc;c++){vector<int> w(m);for(int t=0;t<m;t++)w[t]=cls[c][p[t]];T[c]=idx[w];} pid[code]=ptab.size(); ptab.push_back(T);
  }while(next_permutation(p.begin(),p.end()));
  vector<pair<u128,u128>> cur; {int b[16];for(int i=0;i<N;i++)b[i]=idx[a]; cur.push_back({canon(b,N),1});} size_t peak=1;
  for(int n=N;n>1;n--){ vector<Worker> w(TH); atomic<size_t> nx(0); vector<thread> th;
    for(int q=0;q<TH;q++)th.emplace_back([&,q]{ for(;;){ size_t b=nx.fetch_add(128); if(b>=cur.size())break;
      for(size_t i=b;i<min(cur.size(),b+128);i++){ int c[16]; u128 k=cur[i].first; for(int z=n-1;z>=0;z--){c[z]=(int)(k&511);k>>=9;}
        int best=0; for(int z=1;z<n;z++)if(conc[c[z]]>conc[c[best]])best=z; Worker&x=w[q]; for(int t=0;t<m;t++)x.need[t]=cls[c[best]][t];
        x.ng=0; for(int z=0;z<n;z++){ if(z==best)continue; if(x.ng&&x.g[x.ng-1]==c[z])x.mu[x.ng-1]++; else{x.g[x.ng]=c[z];x.mu[x.ng++]=1;} }
        x.go(0,0,x.mu[0],0,cur[i].second); } } });
    for(auto&t:th)t.join(); vector<vector<pair<u128,u128>>> res(SH); atomic<int> sx(0); th.clear();
    for(int q=0;q<TH;q++)th.emplace_back([&]{int s;while((s=sx++)<SH){Map M;for(auto&x:w){for(auto&kv:x.out[s])add(M[kv.first],kv.second);Map().swap(x.out[s]);}res[s].assign(M.begin(),M.end());}});
    for(auto&t:th)t.join(); cur.clear(); for(auto&s:res)cur.insert(cur.end(),s.begin(),s.end()); peak=max(peak,cur.size()); }
  u128 R=0; vector<int> z(m,0); int zero=idx[z]; for(auto&x:cur) if((int)(x.first&511)==zero) add(R,x.second);
  if(overflow_flag) return puts("overflow of 128-bit integers"),1;
  string s; u128 q=R; do{s+=char('0'+(int)(q%10));q/=10;}while(q); reverse(s.begin(),s.end());
  double lR=0; {double x=0; for(char ch:s)x=x*10+(ch-'0'); lR=log(x);} double cc=0.5*log(2.0)+0.25; int r=all.size();
  auto W=[&](int d){return N*(lgamma(d+1.0)-d/2.0*log((double)d));}; double P=(r-1)*cc+W(D),U=0; for(int d:all){P-=W(d);U+=-0.25+1.0/(12*d);} U/=N;
  printf("N=%d list:",N); for(int d:all)printf(" %d",d); printf("  R=%s  sum u/N=%.4f  log(R/Phi)=%.4f  eps=%.5f  N*eps=%.4f  peak states=%zu\n",s.c_str(),U,lR-P,lR-P-U,N*(lR-P-U),peak); return 0; }
