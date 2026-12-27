// k rows (even), random profile (phi_u),(psi_v) with sizes |S_ij| = |T_ij|; independent uniform bijections in the cells.
// Estimates P(E), P(E_row), P(E_col), P(A) and prints P(E)P(A)/(P(E_row)P(E_col)) and the sign of the profile (expected 1 + sign).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <chrono>
#include <cmath>
using namespace std; typedef unsigned long long u64; u64 st=88172645463325252ULL; u64 nx(){st^=st<<13;st^=st>>7;st^=st<<17;return st;} int rn(int k){return (int)((nx()>>20)%k);}
int sg(vector<int> p){int s=1,n=p.size();vector<int>f(n,0);for(int i=0;i<n;i++)if(!f[i]){int c=0,x=i;while(!f[x]){f[x]=1;x=p[x];c++;}if(!(c&1))s=-s;}return s;}
int main(int c,char**v){int k=atoi(v[1]),m=atoi(v[2]);double lim=atof(v[3]);st^=(u64)atoi(v[4])*0x9E3779B97F4A7C15ULL;for(int i=0;i<50;i++)nx();
 vector<vector<int>> ph(m,vector<int>(k)),ps; for(auto&p:ph){for(int i=0;i<k;i++)p[i]=i;for(int i=k-1;i>0;i--)swap(p[i],p[rn(i+1)]);}
 if(c>5&&atoi(v[5])){ // force sign -1: three left vertices with the even permutations of colours 0,1,2, the right ones with the odd ones
  int ev[3][3]={{0,1,2},{1,2,0},{2,0,1}},od[3][3]={{0,2,1},{1,0,2},{2,1,0}}; for(int a=0;a<3;a++)for(int i=0;i<k;i++)ph[a][i]=i<3?ev[a][i]:i; ps=ph; for(int a=0;a<3;a++)for(int i=0;i<3;i++)ps[a][i]=od[a][i]; } else ps=ph; // same multiset of permutations gives equal sizes; perturb psi by moves which keep the sizes: swap columns of two vertices on a cycle of rows
 for(int t=0;t<200*m;t++){int a=rn(m),b=rn(m);if(a==b)continue; // exchange, for the rows of one cycle of psi_a^{-1}psi_b type structure
  vector<int>pos(k);for(int i=0;i<k;i++)pos[ps[a][i]]=i; int i=rn(k),j=i;vector<int>cy;do{cy.push_back(j);j=pos[ps[b][j]];}while(j!=i); for(int x:cy)swap(ps[a][x],ps[b][x]);}
 int s=1;for(auto&p:ph)s*=sg(p);for(auto&p:ps)s*=sg(p);
 vector<vector<int>>S(k*k),T(k*k);for(int u=0;u<m;u++)for(int i=0;i<k;i++){S[i*k+ph[u][i]].push_back(u);T[i*k+ps[u][i]].push_back(u);}
 vector<int>row(k*m),rinv(k*m),col(k*m),cinv(k*m);double nE=0,nr=0,nc=0,nA=0,N=0;auto t0=chrono::steady_clock::now();
 auto single=[&](vector<int>&A,vector<int>&I){for(int i=0;i+1<k;i+=2){int x=0,n=0;do{x=I[(i+1)*m+A[i*m+x]];n++;}while(x);if(n!=m)return false;}return true;};
 while(1){if(!((long)N&65535)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>lim)break;N++;
  for(int e=0;e<k*k;e++){auto&t=T[e];int n=t.size();for(int i=n-1;i>0;i--)swap(t[i],t[rn(i+1)]);int a=e/k,b=e%k;for(int i=0;i<n;i++){int u=S[e][i],w=t[i];row[a*m+u]=w;rinv[a*m+w]=u;col[b*m+u]=w;cinv[b*m+w]=u;}}
  bool r=single(row,rinv),q=single(col,cinv);nr+=r;nc+=q;nE+=(r&&q);
  // A: no cycle common to a row pair and a column pair: cycles of row pair (i,i+1) whose edges alternate between cells (i,b),(i+1,b^1)
  if(((long)N&15)==0){bool ok=true;for(int i=0;i+1<k&&ok;i+=2)for(int u=0;u<m&&ok;u++){int b=ph[u][i];int x=u,n=0;while(1){if(b==k-1+(k&1?0:1)||ph[x][i]!=b||ph[x][i+1]!=(b^1))break;int w=row[i*m+x];if(ps[w][i+1]!=(b^1))break;x=rinv[(i+1)*m+w];n++;if(x==u){ok=false;break;}if(n>m)break;}}nA+=ok*16;}}
 double pr=nr/N,pc=nc/N,pE=nE/N,pA=nA/N;printf("k=%d m=%d sign=%+d N=%.2g  P(E)=%.3e  ratio P(E)P(A)/(P(row)P(col)) = %.3f +- %.3f   P(A)=%.3f (exp(-1/2)-type value %.3f)\n",k,m,s,N,pE,pE*pA/(pr*pc),nE>0?pE*pA/(pr*pc)/sqrt(nE):0.0,pA,pow(1-1.0/((k-1)*(k-1)),k*k/2.0));}
