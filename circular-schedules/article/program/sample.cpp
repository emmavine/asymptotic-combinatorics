// Random 1-factorizations of K_N.
// Phase 1: sequential process (uniform perfect matching of the remaining graph,
//          sampled by a rejection-free worm chain with uniform stationary law).
// Phase 2: heat-bath sweeps on triples of colours for the UNIFORM law on 1-factorizations
//          (Metropolis with weight Col(G-M), G = union of three colours).
// usage: sample N samples loops sweeps seed
// One line per sample: the adjacency matrix of the graph of Hamiltonian pairs of rounds, row by row.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static u64 s[2];
static inline u64 rnd(){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline int ri(int n){return (int)((unsigned __int128)rnd()*n>>64);}
int N;
struct G{vector<vector<int>>a;};
bool initMatching(const vector<vector<int>>&adj, vector<int>&m){
  fill(m.begin(),m.end(),-1);
  vector<int>p(N);iota(p.begin(),p.end(),0);for(int i=N-1;i>0;i--)swap(p[i],p[ri(i+1)]);
  for(int u:p)if(m[u]<0){int d=adj[u].size();int st=ri(d);for(int k=0;k<d;k++){int w=adj[u][(st+k)%d];if(m[w]<0){m[u]=w;m[w]=u;break;}}}
  // random-walk augmentation
  for(int v=0;v<N;v++)if(m[v]<0){
    int h=v; long steps=0;
    while(true){ if(++steps>200000L) return false;
      int w=adj[h][ri(adj[h].size())];
      if(m[w]<0 && w!=h){m[h]=w;m[w]=h;break;}
      if(w==h)continue; int x=m[w]; m[w]=h;m[h]=w;m[x]=-1;h=x; }
  }
  return true;
}
// one worm loop: symmetric kernel on perfect matchings of a regular graph
void worm(const vector<vector<int>>&adj, vector<int>&m,int j){
  int t=ri(N),h=m[t]; m[t]=-1;m[h]=-1;
  while(true){int w=adj[h][ri(j)]; if(w==t){m[h]=t;m[t]=h;return;} int x=m[w];m[w]=h;m[h]=w;m[x]=-1;h=x;}
}
int cyccount(const vector<int>&a,const vector<int>&b,int*len){int c=0;static vector<char>seen;seen.assign(N,0);
  for(int v=0;v<N;v++)if(!seen[v]){int L=0,x=v;while(!seen[x]){seen[x]=1;int y=a[x];seen[y]=1;x=b[y];L+=2;}len[c++]=L;}return c;}
int main(int argc,char**argv){N=atoi(argv[1]);long R=atol(argv[2]);int loops=atoi(argv[3]);double sweeps=atof(argv[4]);s[0]=atoll(argv[5])*0x9E3779B97F4A7C15ULL+1;s[1]=0xD1B54A32D192ED03ULL^s[0]<<7;for(int i=0;i<50;i++)rnd();
  int D=N-1;long fails=0;vector<int>len(N);
  for(long r=0;r<R;){
    vector<vector<int>>adj(N);for(int u=0;u<N;u++)for(int v=0;v<N;v++)if(u!=v)adj[u].push_back(v);
    vector<vector<int>>F;bool ok=true;vector<int>m(N);
    for(int j=D;j>=1;j--){ if(!initMatching(adj,m)){ok=false;break;}
      for(int l=0;l<loops;l++)worm(adj,m,j);
      F.push_back(m);for(int u=0;u<N;u++){auto&A=adj[u];A.erase(find(A.begin(),A.end(),m[u]));}}
    if(!ok){fails++;continue;}
    long T=(long)(sweeps*D*(D-1)/6);
    vector<vector<int>>a3(N,vector<int>(3)),a2(N,vector<int>(2));
    auto weight=[&](const vector<int>&M,vector<int>&b,vector<int>&c)->int{ // complement of M in cubic: 2-regular; return #cycles or -1; colour it uniformly
      vector<char>seen(N,0);int cy=0;
      for(int u=0;u<N;u++){int k=0;for(int e:a3[u])if(e!=M[u])a2[u][k++]=e;}
      for(int v=0;v<N;v++)if(!seen[v]){int L=0;int prev=-1,x=v;bool first=rnd()&1;vector<int>cyc;
        while(!seen[x]){seen[x]=1;cyc.push_back(x);L++;int y=(a2[x][0]!=prev)?a2[x][0]:a2[x][1];prev=x;x=y;}
        if(L&1)return -1;cy++;
        for(int k=0;k<L;k++){int y=cyc[k],z=cyc[(k+1)%L];if(((k&1)==0)==first){b[y]=z;b[z]=y;}else{c[y]=z;c[z]=y;}}}
      return cy;};
    vector<int>b(N),c(N),b2(N),c2(N);
    for(long t=0;t<T;t++){int i=ri(D),j=ri(D-1);if(j>=i)j++;int k;do k=ri(D);while(k==i||k==j);
      for(int u=0;u<N;u++){a3[u][0]=F[i][u];a3[u][1]=F[j][u];a3[u][2]=F[k][u];}
      m=F[i];int w=weight(m,b,c);
      for(int l=0;l<3;l++){vector<int>m2=m;worm(a3,m2,3);int w2=weight(m2,b2,c2);if(w2<0)continue;if(w2>=w||(rnd()>>11)*0x1.0p-53<ldexp(1.0,w2-w)){m=m2;w=w2;b=b2;c=c2;}}
      F[i]=m;F[j]=b;F[k]=c;}
    for(int i=0;i<D;i++){for(int j=0;j<D;j++)putchar(i!=j&&cyccount(F[i],F[j],len.data())==1?'1':'0');putchar(' ');}
    putchar('\n');r++;}
  fprintf(stderr,"N=%d fails=%ld\n",N,fails);}
