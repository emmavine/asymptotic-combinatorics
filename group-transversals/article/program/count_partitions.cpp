// Number of partitions of the multiplication table of a finite group into transversals, for the groups of order at most 9.
// Two independent counts: (1) exact cover by complete transversals, class by class;
// (2) row by row, as proper colourings of the cells of a row by the classes (transfer over sets of states), for n <= 7.
#include <cstdio>
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <array>
#include <functional>
using namespace std;
typedef unsigned long long u64;
typedef vector<vector<int>> Table;
Table cyc(int n){ Table t(n,vector<int>(n)); for(int i=0;i<n;i++)for(int j=0;j<n;j++)t[i][j]=(i+j)%n; return t; }
Table prod(const Table&a,const Table&b){ int p=a.size(),q=b.size(); Table t(p*q,vector<int>(p*q));
  for(int i=0;i<p*q;i++)for(int j=0;j<p*q;j++)t[i][j]=a[i/q][j/q]*q+b[i%q][j%q]; return t; }
// elements r^i s^e; s r s^-1 = r^-1; s^2 = r^z
Table twisted(int m,int z){ int n=2*m; Table t(n,vector<int>(n));
  for(int x=0;x<n;x++)for(int y=0;y<n;y++){ int i=x%m,e=x/m,j=y%m,f=y/m; int k=i+(e? m-j:j); int g=e+f; if(g==2){g=0;k+=z;} t[x][y]=(k%m)+m*g; } return t; }
bool isgroup(const Table&t){ int n=t.size(); for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++) if(t[t[a][b]][c]!=t[a][t[b][c]]) return false; return true; }
int n; Table L; struct Mask{u64 a,b;};
vector<Mask> byc[12]; long long ntr;
void gen(int r,int cu,int su,Mask m,int c0){ if(r==n){ byc[c0].push_back(m); ntr++; return; }
  for(int c=0;c<n;c++) if(!(cu>>c&1)){ int s=L[r][c]; if(su>>s&1) continue; Mask k=m; int p=r*n+c; if(p<64)k.a|=1ull<<p; else k.b|=1ull<<(p-64); gen(r+1,cu|1<<c,su|1<<s,k,r?c0:c);} }
u64 cover(int c,Mask used){ if(c==n) return 1; u64 t=0; for(auto&m:byc[c]) if(!((m.a&used.a)|(m.b&used.b))) t+=cover(c+1,{used.a|m.a,used.b|m.b}); return t; }
// second method: state = for each class (named by its column in row 0) the sets of used columns and symbols
u64 rows(){ map<vector<int>,u64> cur; vector<int> s(2*n); for(int c=0;c<n;c++){ s[2*c]=1<<c; s[2*c+1]=1<<L[0][c]; } cur[s]=1;
  for(int r=1;r<n;r++){ map<vector<int>,u64> nx; for(auto&kv:cur){ vector<int> st=kv.first; int used=0;
      function<void(int)> rec=[&](int c){ if(c==n){ nx[st]+=kv.second; return; } int b=1<<c,sy=1<<L[r][c];
        for(int k=0;k<n;k++) if(!(used>>k&1)&&!(st[2*k]&b)&&!(st[2*k+1]&sy)){ used|=1<<k; st[2*k]|=b; st[2*k+1]|=sy; rec(c+1); used&=~(1<<k); st[2*k]&=~b; st[2*k+1]&=~sy; } };
      rec(0);} cur.swap(nx);} u64 t=0; for(auto&kv:cur) t+=kv.second; return t; }
int main(){ Table c2=cyc(2); vector<pair<string,Table>> G={{"Z3",cyc(3)},{"Z4",cyc(4)},{"Z2^2",prod(c2,c2)},{"Z5",cyc(5)},{"Z6",cyc(6)},{"S3",twisted(3,0)},{"Z7",cyc(7)},
   {"Z8",cyc(8)},{"Z4xZ2",prod(cyc(4),c2)},{"Z2^3",prod(prod(c2,c2),c2)},{"D8",twisted(4,0)},{"Q8",twisted(4,2)},{"Z9",cyc(9)},{"Z3^2",prod(cyc(3),cyc(3))}};
  for(auto&g:G){ L=g.second; n=L.size(); if(!isgroup(L)){ printf("%s: not a group\n",g.first.c_str()); return 1; }
    for(auto&v:byc) v.clear(); ntr=0; gen(0,0,0,{0,0},0); u64 d=ntr?cover(0,{0,0}):0;
    printf("%-6s n=%d transversals=%lld partitions=%llu",g.first.c_str(),n,ntr,d); if(n<=6){ u64 e=rows(); printf(" second count=%llu %s",e,e==d?"ok":"DIFFERENT"); } printf("\n"); fflush(stdout); } }
