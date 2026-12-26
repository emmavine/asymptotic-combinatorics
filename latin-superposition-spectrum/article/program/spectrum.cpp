// For a fixed Latin square J of order n, searches Latin squares K with many different values of r(J,K), the number of
// different pairs. K moves by random refactorizations of three symbols, rows or columns; the walk is driven to a target value,
// which sweeps from n to n^2. Prints the values which were never met near n, and the first later one: this proves nothing about them.
// Usage: spectrum n kind sweeps seed     kind: z (addition table of Z/n), e (elementary abelian 2-group), r (random)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; mt19937_64 rng; int n; typedef vector<int> Sq; Sq J; vector<int> cnt; int r; vector<char> met;
int R(int m){return (int)(rng()%m);}
struct Ch{int c,o,w;}; // cell, old symbol, new symbol
void apply(Sq&K,const vector<Ch>&v,bool rev){ for(auto&h:v){int a=J[h.c],o=rev?h.w:h.o,w=rev?h.o:h.w; if(--cnt[a*n+o]==0)r--; if(cnt[a*n+w]++==0)r++; K[h.c]=w;} met[r]=1; }
// Refactorization of three classes. A Latin square is a set of triples (row, column, symbol). Choose one of the three
// coordinates and three of its values; the cells with these values form a 3-regular bipartite graph between the two other
// coordinates, which is divided at random into three perfect matchings.
bool move(const Sq&K,vector<Ch>&v){ v.clear(); int t=R(3); int h[3]; h[0]=R(n); do h[1]=R(n); while(h[1]==h[0]); do h[2]=R(n); while(h[2]==h[0]||h[2]==h[1]);
 static vector<int> P[3]; for(auto&q:P)q.assign(n,0); // P[i][u]=w : the triple with the value h[i] and the coordinates u, w
 for(int i=0;i<3;i++)for(int u=0;u<n;u++){ if(t==0){int y=0;while(K[u*n+y]!=h[i])y++;P[i][u]=y;} else if(t==1)P[i][u]=K[h[i]*n+u]; else P[i][u]=K[u*n+h[i]]; }
 // random perfect matching by random augmentation
 vector<int> to(n,-1),from(n,-1); vector<int> ord(n); for(int i=0;i<n;i++)ord[i]=i; shuffle(ord.begin(),ord.end(),rng);
 for(int s:ord){ int u=s; while(true){ int i=R(3),w=P[i][u]; int o=from[w]; from[w]=u; to[u]=i; if(o<0)break; to[o]=-1; u=o; } } // random walk version
 // the rest is 2-regular: divide it along its cycles
 vector<int> a(n,-1); vector<int> inv[3]; for(int i=0;i<3;i++){inv[i].assign(n,0);for(int u=0;u<n;u++)inv[i][P[i][u]]=u;}
 for(int s=0;s<n;s++)if(a[s]<0){ int u=s; int e=(to[u]+1+R(2))%3; while(a[u]<0){ a[u]=e; int w=P[e][u]; int u2=-1,e2=-1; for(int i=0;i<3;i++){int c=inv[i][w]; if(!(c==u&&i==e)&&to[c]!=i){u2=c;e2=i;}} u=u2; e=3-to[u]-e2; } }
 int perm[3]={0,1,2}; shuffle(perm,perm+3,rng);
 for(int u=0;u<n;u++){ int c0=to[u],c1=a[u],c2=3-c0-c1; int c[3]={c0,c1,c2}; for(int q=0;q<3;q++){ int w=P[c[q]][u]; // now the triple (u,w) gets the value h[perm[q]]
   if(t==0){ v.push_back({u*n+w,h[c[q]],h[perm[q]]}); } else if(t==1){ v.push_back({h[perm[q]]*n+u,K[h[perm[q]]*n+u],w}); } else { v.push_back({u*n+h[perm[q]],K[u*n+h[perm[q]]],w}); } } }
 return true; }
void scramble(Sq&K,int s){vector<Ch>v; for(int i=0;i<s;i++) if(move(K,v)) for(auto&h:v)K[h.c]=h.w;}
int main(int ac,char**av){ n=atoi(av[1]); char kind=av[2][0]; int sweeps=atoi(av[3]); rng.seed(atoi(av[4])); J.assign(n*n,0);
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)J[x*n+y]=kind=='e'?(x^y):(x+y)%n; if(kind=='r')scramble(J,200*n);
 met.assign(n*n+1,0); vector<Ch>v; uniform_real_distribution<double>u01(0,1);
 for(int s=0;s<sweeps;s++){ Sq K=J; if(s%2)scramble(K,20*n); cnt.assign(n*n,0); r=0; for(int c=0;c<n*n;c++)if(cnt[J[c]*n+K[c]]++==0)r++; met[r]=1;
  int steps=400; for(int k=0;k<=steps;k++){ double tar=n+(double)(n*n-n)*(s%2?steps-k:k)/steps; double T=0.3+R(3)*0.5;
   for(int i=0;i<300;i++){ if(!move(K,v))continue; int old=r; apply(K,v,false); double d=fabs(r-tar)-fabs(old-tar); if(d>0&&u01(rng)>exp(-d/T))apply(K,v,true);} } }
 printf("n=%d J=%s: values not met up to n+12:",n,kind=='z'?"Z_n":kind=='e'?"F_2^d":"random"); for(int q=n;q<=n+12;q++)if(!met[q])printf(" n+%d",q-n);
 int f=n+13; while(f<=n*n&&met[f])f++; int c=0,m=n; for(int q=n;q<=n*n;q++){c+=met[q];if(met[q])m=q;} printf("; next value not met: %d of n^2=%d; largest value met: %d; number of values met: %d\n",f,n*n,m,c); }

