// Exact quantities of the second part of the paper, for n <= 6 (long double arithmetic).
// Part 1: number N_j of j-regular bipartite graphs, z_j = mean permanent, E|Z/z_j-1|, sum Col, second moment of f_j; identity N_j z_j = N_{j-1} z_{n-j+1};
//         P_n = prod z_j against the number of Latin squares.
// Part 2: relative entropy H_t of the first t rows (uniform Latin square against row by row drawing), t = 1..n.
#include <bits/stdc++.h>
using namespace std; typedef long double ld; int n;
int per(const unsigned*r){static int f[64];int M=1<<n;fill(f,f+M,0);f[0]=1;for(int S=0;S<M;S++)if(f[S]){int i=__builtin_popcount(S);if(i==n)break;unsigned a=r[i]&~S;while(a){unsigned b=a&-a;a^=b;f[S|b]+=f[S];}}return f[M-1];}
map<vector<unsigned>,ld> memo;
ld Col(vector<unsigned> r,int j){ if(j==0)return 1; if(j==1)return 1; sort(r.begin(),r.end()); auto it=memo.find(r); if(it!=memo.end())return it->second; ld s=0; vector<unsigned>q=r;
  function<void(int,unsigned)>f=[&](int i,unsigned u){if(i==n){s+=Col(q,j-1);return;}for(unsigned a=r[i]&~u;a;a&=a-1){unsigned b=a&-a;q[i]=r[i]&~b;f(i+1,u|b);}};f(0,0);return memo[r]=s;}
ld Nj[8],zj[8],er[8],C1[8],C2[8];
void enumj(int j){vector<unsigned>S;for(unsigned s=0;s<(1u<<n);s++)if(__builtin_popcount(s)==j)S.push_back(s);vector<unsigned>r(n);vector<int>cap(n,j);
  vector<pair<ld,int>>all; ld N=0,Z=0,c1=0,c2=0;
  function<void(int,int,ld,int)>rec=[&](int i,int from,ld w,int mult){if(i==n){int z=per(r.data());N+=w;Z+=w*z;ld c=Col(r,j);c1+=w*c;c2+=w*c*c;all.push_back({w,z});return;}
    for(int s=from;s<(int)S.size();s++){bool ok=true;for(int y=0;y<n;y++)if(S[s]>>y&1&&!cap[y])ok=false;if(!ok)continue;for(int y=0;y<n;y++)if(S[s]>>y&1)cap[y]--;int m=(i&&s==from&&r[i-1]==S[s])?mult+1:1;r[i]=S[s];rec(i+1,s,w*(i+1)/m,m);for(int y=0;y<n;y++)if(S[s]>>y&1)cap[y]++;}};
  rec(0,0,1,0);Nj[j]=N;zj[j]=Z/N;er[j]=0;for(auto&p:all)er[j]+=p.first*fabsl(p.second/zj[j]-1)/N;C1[j]=c1;C2[j]=c2;}
ld Ltot; vector<ld> H; vector<unsigned> G;
// returns number of completions of the prefix; lz = sum of log Z over the prefix
ld rec(int t,ld lz,vector<ld>&acc){ // acc[t] accumulates completions * (log completions + lz)
  if(t==n)return 1; int z=per(G.data()); ld lz2=lz+logl(z),tot=0; vector<unsigned>r=G;
  function<void(int,unsigned)>f=[&](int i,unsigned u){if(i==n){ld c=rec(t+1,lz2,acc);tot+=c;acc[t+1]+=c*(logl(c)+lz2);return;}for(unsigned a=r[i]&~u;a;a&=a-1){unsigned b=a&-a;G[i]=r[i]&~b;f(i+1,u|b);G[i]=r[i];}};
  f(0,0);return tot;}
int main(int a,char**b){n=atoi(b[1]);for(int j=1;j<=n;j++){enumj(j);memo.clear();}Nj[0]=1;ld P=1,L=C1[n];
  for(int j=1;j<=n;j++){P*=zj[j];ld fact=C1[j]/(Nj[j]*P);printf("n=%d j=%d N_j=%.0Lf z_j=%.6Lf E|Z/z-1|=%.5Lf E f_j=%.5Lf E f_j^2=%.5Lf\n",n,j,Nj[j],zj[j],er[j],fact,C2[j]/(Nj[j]*P*P));}
  bool okid=true;
  for(int j=1;j<=n;j++){ld d=Nj[j]*zj[j]-Nj[j-1]*zj[n-j+1];if(fabsl(d)>1e-9*Nj[j]*zj[j]){okid=false;printf("IDENTITY FAILS j=%d\n",j);}}
  printf("identity N_j z_j = N_{j-1} z_{n-j+1}, all j: %s\n",okid?"ok":"FAILS");
  printf("Latin squares L=%.0Lf  L/P_n=%.6Lf\n",L,L/P);
  G.assign(n,(1u<<n)-1);vector<ld>acc(n+1,0);
  // first row = identity by symmetry (symbols)
  for(int i=0;i<n;i++)G[i]&=~(1u<<i);ld f=1;for(int i=2;i<=n;i++)f*=i;ld c=rec(1,logl(f),acc);acc[1]=c*(logl(c)+logl(f));Ltot=c*f;printf("check L=%.0Lf  H_t:",Ltot);
  for(int t=1;t<=n;t++)printf(" %.6Lf",acc[t]/c-logl(Ltot));puts("");}
