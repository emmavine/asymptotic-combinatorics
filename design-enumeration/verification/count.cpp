// Exact number of labelled simple 2-(n,3,lambda) designs, for 6 <= n <= 12. The case (11,3) needs more than
// two gigabytes of memory: use count_parts.cpp for it.
// The point of smallest weight is removed at each step; the residual multigraphs are memoized
// up to relabelling.  Usage: g++ -O2 -o count count.cpp ; ./count 10 4
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u; typedef unsigned long long U;
typedef array<unsigned char,121> M; // k*k
struct H{size_t operator()(const string&s)const{return hash<string>()(s);}};
static vector<unordered_map<string,u>> memo(13);
static inline U mix(U x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;return x^(x>>32);}
#define W(i,j) w[(i)*11+(j)]
static int budget;
static void refine(const M&w,int k,U*c){
  int nc=0;for(int r=0;r<k;r++){U d[11];for(int i=0;i<k;i++){U s=0;for(int j=0;j<k;j++)if(j!=i)s+=mix(c[j]*8+W(i,j)+1);d[i]=mix(s^(c[i]*0x12345678ABCDEFULL));}
    U t[11];copy(d,d+k,t);sort(t,t+k);int m=unique(t,t+k)-t;copy(d,d+k,c);if(m==nc||m==k)break;nc=m;}}
static void canon(const M&w,int k,U*c0,string&best){
  U c[11];copy(c0,c0+k,c);refine(w,k,c);int o[11];iota(o,o+k,0);sort(o,o+k,[&](int a,int b){return c[a]<c[b];});
  int p=-1;for(int i=0;i+1<k;i++)if(c[o[i]]==c[o[i+1]]){p=i;break;}
  if(p<0||budget<=0){budget--;string s;s.reserve(k*(k-1)/2);for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)s+=(char)W(o[i],o[j]);if(best.empty()||s<best)best=s;return;}
  for(int i=p;i<k&&c[o[i]]==c[o[p]];i++){U e[11];copy(c,c+k,e);e[o[i]]=mix(c[o[i]]+77);canon(w,k,e,best);if(budget<=0)break;}
}
static u f(const M&w,int k);
struct En{M w;int k;int dg[11];u tot;U mult;
  void row(int i){if(i==k){tot+=f(w,k);return;}
    if(dg[i]==0){row(i+1);return;} ch(i,i+1);}
  void ch(int i,int j){if(dg[i]==0){row(i+1);return;}
    int av=0;for(int x=j;x<k;x++)av+=(dg[x]>0&&W(i,x)>0);if(av<dg[i])return;
    for(int x=j;x<k;x++)if(dg[x]>0&&W(i,x)>0){dg[i]--;dg[x]--;W(i,x)--;W(x,i)--;ch(i,x+1);dg[i]++;dg[x]++;W(i,x)++;W(x,i)++;
      av--;if(av<dg[i])return;}}
};
static u f(const M&w0,int k){
  const M&w=w0;
  if(k==3){return W(0,1)==W(0,2)&&W(0,1)==W(1,2)&&W(0,1)<=1;}
  int tot=0;int rs[11];for(int i=0;i<k;i++){rs[i]=0;for(int j=0;j<k;j++)if(j!=i){if(W(i,j)>k-2)return 0;rs[i]+=W(i,j);}if(rs[i]&1)return 0;tot+=rs[i];}
  if((tot/2)%3)return 0;
  U c[11];for(int i=0;i<k;i++)c[i]=1;string key;budget=24;canon(w,k,c,key);
  auto it=memo[k].find(key);if(it!=memo[k].end())return it->second;
  M v;v.fill(0);int p=0;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){v[i*11+j]=v[j*11+i]=key[p++];}
  // remove the vertex of extreme row sum
  int b=0,bs=1<<30;for(int i=0;i<k;i++){int s=0;for(int j=0;j<k;j++)if(j!=i)s+=min<int>(v[i*11+j],k-2-v[i*11+j]);if(s<bs){bs=s;b=i;}}
  En e;e.k=k-1;e.tot=0;e.w.fill(0);int m[11],q=0;for(int i=0;i<k;i++)if(i!=b)m[q++]=i;
  for(int i=0;i<k-1;i++){e.dg[i]=v[b*11+m[i]];for(int j=0;j<k-1;j++)if(i!=j)e.w[i*11+j]=v[m[i]*11+m[j]];}
  e.row(0);memo[k][key]=e.tot;return e.tot;}
static string S(u x){if(!x)return"0";string s;while(x){s+=char('0'+(int)(x%10));x/=10;}reverse(s.begin(),s.end());return s;}
int main(int a,char**v){int n=atoi(v[1]),l=atoi(v[2]);
  // first link: l-regular graph on n-1 points, first neighbourhood fixed, multiplicity C(n-2,l)
  En e;int k=n-1;e.k=k;e.tot=0;e.w.fill(0);for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j)e.w[i*11+j]=l;for(int i=0;i<k;i++)e.dg[i]=l;
  for(int x=1;x<=l;x++){e.dg[0]--;e.dg[x]--;e.w[x]--;e.w[x*11]--;}
  e.row(1);u c=1;for(int i=0;i<l;i++)c=c*(n-2-i)/(i+1);
  printf("n=%d lambda=%d D=%s states",n,l,S(e.tot*c).c_str());for(int i=4;i<n;i++)printf(" %zu",memo[i].size());puts("");}
