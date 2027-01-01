// Exact number of labelled simple 2-(n,3,lambda) designs, for 6 <= n <= 11 and lambda <= 3, in parts.
// Written independently of count.cpp. The numbers of ways to reach each state are computed down to 8 points, and the
// numbers of completions from 7 points. A state is a multigraph up to relabelling.
// Usage: g++ -O2 -fopenmp -o count_parts count_parts.cpp ; ./count_parts n lambda i k
// prints the contribution of part i, 0 <= i < k, of the states with 9 points. The k contributions add up to the answer.
// For n <= 9 use i = 0 and k = 1.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned __int128 K; typedef unsigned long long U;
static inline U mx(U x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);}
static inline U hk(K x){return mx((U)x^mx((U)(x>>64)+12345));}
struct S{int k;signed char w[10][10];};
static K pack(const S&s,const int*o){K r=0;for(int i=0;i<s.k;i++)for(int j=i+1;j<s.k;j++)r=r<<2|(K)s.w[o[i]][o[j]];return r;}
static S unpack(K r,int k){S s;s.k=k;for(int i=k-1;i>=0;i--){s.w[i][i]=0;for(int j=k-1;j>i;j--){s.w[i][j]=s.w[j][i]=(int)(r&3);r>>=2;}}return s;}
static void rec(const S&s,U*c,K&best,bool&has,int&bud){int k=s.k;int cls=0;
  for(;;){U d[10];for(int i=0;i<k;i++){U t=0;for(int j=0;j<k;j++)if(j!=i)t+=mx(c[j]+(U)s.w[i][j]*0x9E3779B97F4A7C15ULL);d[i]=mx(t+c[i]*3);}
    U e[10];copy(d,d+k,e);sort(e,e+k);int m=unique(e,e+k)-e;copy(d,d+k,c);if(m==cls||m==k)break;cls=m;}
  int o[10];for(int i=0;i<k;i++)o[i]=i;sort(o,o+k,[&](int a,int b){return c[a]<c[b];});
  int p=-1;for(int i=0;i+1<k;i++)if(c[o[i]]==c[o[i+1]]){p=i;break;}
  if(p<0||bud<=0){bud--;K x=pack(s,o);if(!has||x<best){best=x;has=true;}return;}
  for(int i=p;i<k&&c[o[i]]==c[o[p]];i++){U e[10];copy(c,c+k,e);e[o[i]]=mx(c[o[i]]+99);rec(s,e,best,has,bud);if(bud<=0)break;}}
static K canon(const S&s){U c[10];for(int i=0;i<s.k;i++)c[i]=1;K b=0;bool h=false;int bud=12;rec(s,c,b,h,bud);return b;}
// enumerate links of vertex v
template<class F>struct Lk{S r;int d[10];F&f;Lk(F&g):f(g){}
  void row(int i){while(i<r.k&&d[i]==0)i++;if(i==r.k){f(r);return;}ch(i,i+1);}
  void ch(int i,int j){if(d[i]==0){row(i+1);return;}int av=0;for(int x=j;x<r.k;x++)av+=d[x]>0&&r.w[i][x]>0;if(av<d[i])return;
    for(int x=j;x<r.k;x++)if(d[x]>0&&r.w[i][x]>0){d[i]--;d[x]--;r.w[i][x]--;r.w[x][i]--;ch(i,x+1);d[i]++;d[x]++;r.w[i][x]++;r.w[x][i]++;if(--av<d[i])return;}}};
template<class F>static void expand(const S&s,F f){int v=0,bs=1000;for(int i=0;i<s.k;i++){int t=0;for(int j=0;j<s.k;j++)t+=s.w[i][j];if(t<bs){bs=t;v=i;}}
  Lk<F>l(f);l.r.k=s.k-1;int m[10],q=0;for(int i=0;i<s.k;i++)if(i!=v)m[q++]=i;
  for(int i=0;i<q;i++){l.d[i]=s.w[v][m[i]];for(int j=0;j<q;j++)l.r.w[i][j]=s.w[m[i]][m[j]];}l.row(0);}
typedef unordered_map<U,U> T1;
static const int SH=256;static T1 memo[9][SH];static omp_lock_t lk[9][SH];
static U f(const S&s){int k=s.k;if(k==3)return s.w[0][1]==s.w[0][2]&&s.w[0][1]==s.w[1][2]&&s.w[0][1]<=1;
  int tot=0;for(int i=0;i<k;i++){int r=0;for(int j=0;j<k;j++){if(s.w[i][j]>k-2)return 0;r+=s.w[i][j];}if(r&1)return 0;tot+=r;}if(tot/2%3)return 0;
  U key=(U)canon(s);int h=mx(key)%SH;omp_set_lock(&lk[k][h]);auto it=memo[k][h].find(key);bool ok=it!=memo[k][h].end();U v=ok?it->second:0;omp_unset_lock(&lk[k][h]);if(ok)return v;
  U t=0;expand(unpack(key,k),[&](const S&r){t+=f(r);});
  omp_set_lock(&lk[k][h]);memo[k][h][key]=t;omp_unset_lock(&lk[k][h]);return t;}
static string str(K x){string s;do{s+=char('0'+(int)(x%10));x/=10;}while(x);reverse(s.begin(),s.end());return s;}
int main(int c,char**a){int n=atoi(a[1]),l=atoi(a[2]),part=atoi(a[3]),parts=atoi(a[4]);double t0=omp_get_wtime();
  for(auto&x:lk)for(auto&y:x)omp_init_lock(&y);
  struct HH{size_t operator()(K x)const{return hk(x);}};typedef unordered_map<K,U,HH> MM;
  MM cur;S s;s.k=n-1;for(int i=0;i<n-1;i++)for(int j=0;j<n-1;j++)s.w[i][j]=i==j?0:l;
  U mult=1;for(int i=0;i<l;i++)mult=mult*(n-2-i)/(i+1);
  {auto g=[&](const S&r){cur[canon(r)]++;};Lk<decltype(g)>L(g);L.r=s;for(int i=0;i<n-1;i++)L.d[i]=l;for(int x=1;x<=l;x++){L.d[0]--;L.d[x]--;L.r.w[0][x]--;L.r.w[x][0]--;}L.row(0);}
  int k=n-1;fprintf(stderr,"level %d: %zu states %.1fs\n",k,cur.size(),omp_get_wtime()-t0);
  while(k>9){vector<pair<K,U>>v(cur.begin(),cur.end());vector<MM>sh(SH);vector<omp_lock_t>L(SH);for(auto&x:L)omp_init_lock(&x);
    #pragma omp parallel for schedule(dynamic,1)
    for(size_t i=0;i<v.size();i++)expand(unpack(v[i].first,k),[&](const S&r){K q=canon(r);int h=hk(q)%SH;omp_set_lock(&L[h]);sh[h][q]+=v[i].second;omp_unset_lock(&L[h]);});
    cur.clear();for(auto&x:sh)for(auto&y:x)cur.insert(y);k--;fprintf(stderr,"level %d: %zu states %.1fs\n",k,cur.size(),omp_get_wtime()-t0);}
  vector<pair<K,U>>v(cur.begin(),cur.end());sort(v.begin(),v.end());MM().swap(cur);
  if(part<0){ // statistics only: sample transitions to the next level
    U tr=0;size_t step=max<size_t>(1,v.size()/2000),cnt=0;for(size_t i=0;i<v.size();i+=step){cnt++;expand(unpack(v[i].first,k),[&](const S&){tr++;});}
    printf("level %d states %zu, mean transitions %.1f\n",k,v.size(),(double)tr/cnt);return 0;}
  K total=0;
  if(k<=8){for(auto&x:v)total+=(K)x.second*f(unpack(x.first,k));}
  else{ // level 9 -> 8, from one residue class of the sorted 9-point states
    vector<unordered_map<U,K>>sh(SH);vector<omp_lock_t>L(SH);for(auto&x:L)omp_init_lock(&x);
    #pragma omp parallel for schedule(dynamic,64)
    for(size_t i=part;i<v.size();i+=parts)expand(unpack(v[i].first,9),[&](const S&r){U q=(U)canon(r);U h=mx(q);int g=h%SH;omp_set_lock(&L[g]);sh[g][q]+=v[i].second;omp_unset_lock(&L[g]);});
    size_t z=0;for(auto&x:sh)z+=x.size();fprintf(stderr,"level 8: %zu states %.1fs\n",z,omp_get_wtime()-t0);
    #pragma omp parallel
    {K loc=0;
     #pragma omp for schedule(dynamic,1)
     for(int g=0;g<SH;g++)for(auto&x:sh[g]){U t=0;expand(unpack(x.first,8),[&](const S&r){t+=f(r);});loc+=x.second*(K)t;}
     #pragma omp critical
     total+=loc;}
  }
  size_t m7=0;for(auto&x:memo[7])m7+=x.size();
  printf("n=%d l=%d part %d/%d partial*mult=%s  (7-point table %zu, %.1fs)\n",n,l,part,parts,str(total*mult).c_str(),m7,omp_get_wtime()-t0);}
