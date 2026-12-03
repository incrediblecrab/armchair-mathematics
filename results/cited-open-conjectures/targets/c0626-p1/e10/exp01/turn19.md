```python
import itertools as it
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
import numpy as np

# An attainable indexed count, including an independent check of the
# 27-to-30 identity on a prefix which itself has no 15-zero.
p = 3**np.arange(7)
V = (np.arange(2187)[:, None] // p % 3).astype(np.int16)
neg = ((-V) % 3) @ p
def label(v):
    return int((v % 3) @ p)
def counts(S):
    F = np.zeros((16, 2187), dtype=np.int64)
    F[0, 0] = 1
    for x in S:
        F[1:] += F[:-1, ((V-V[x]) % 3) @ p]
    return F
S = [0]*15 + [1]*2 + [int(z) for y in p[1:] for z in (y, y+1)]
T = S + [label(-V[S].sum(0))]
R = T.copy()
abc = [0, 3, 9]
for x in abc:
    R.remove(x)
F = counts(R)
n14 = F[14, neg[abc]].tolist()
nS, nT = int(counts(S)[15, 0]), int(counts(T)[15, 0])
assert nT == 2*(int(F[15, 0])+sum(n14)) == 2*nS
assert not np.any(V[T].sum(0) % 3)
assert all(label(-V[a]-V[b]) not in T for a,b in it.combinations(set(T),2))
t = label(V[R].sum(0))
M = F[14, neg] == 0
assert not np.any(M & M[((V-V[t]) % 3) @ p])
print("control S:", S, "appended:", T[-1], "odd multiplicities in T:",
      sum(n % 2 for n in Counter(T).values()), "N15(S), N15(T):", nS, nT,
      "N15(R), three N14, |M|:", int(F[15,0]), n14, int(M.sum()), flush=True)

# Independent rank-seven audit. Enumerate multisets of eight columns of a
# 3-by-8 barycentric matrix, not a DFS on the 2187 points. The eighth
# column is forced. Compute holes directly by intersecting the eight
# indexed-subset translations, not by the prefix DP. First try omitting
# the difference-clique sieve altogether. If necessary include it and
# rebuild the common-link coloring certificate.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
constexpr int Q=2187,L=(Q+63)/64;
using Vec=std::vector<int>;using Tri=std::array<int,3>;
struct Mask{uint64_t w[L]{};};
int16_t ad[Q][Q];int ng[Q],val[Q][8],code[Q],pw[8],U[8],C[17][Q];
bool core[Q],eligible[Q];Mask hole[9][Q];
int64_t ch2[Q],ch3[Q+1];std::vector<uint64_t> graph;
std::vector<Tri> weak,strong;long long all,card,swaps;int nodes;
inline int64_t key(int a,int b,int c){
 if(a>b)std::swap(a,b);if(b>c)std::swap(b,c);if(a>b)std::swap(a,b);
 return ch3[c]+ch2[b]+a;
}
inline bool edge(int a,int b,int c){auto k=key(a,b,c);return graph[k>>6]>>(k&63)&1;}
Mask reservoir(const Tri& t,int j){
 int a=t[0],b=t[1],c=t[2],ab=ad[a][b];
 auto &h0=hole[j][0],&ha=hole[j+1][a],&hb=hole[j+1][b],&hc=hole[j+1][c],
      &hab=hole[j+2][ab],&hac=hole[j+2][ad[a][c]],&hbc=hole[j+2][ad[b][c]],
      &habc=hole[j+3][ad[ab][c]];
 Mask ans;
 for(int k=0;k<L;k++)ans.w[k]=h0.w[k]&ha.w[k]&hb.w[k]&hc.w[k]&hab.w[k]&hac.w[k]&hbc.w[k]&habc.w[k];
 return ans;
}
Vec items(const Mask& M){
 Vec out;
 for(int i=0;i<L;i++){auto w=M.w[i];while(w){out.push_back(i*64+__builtin_ctzll(w));w&=w-1;}}
 return out;
}
bool diffs(Vec P,int k,const bool* D){
 if(!k || ++nodes>15000)return true;
 while(int(P.size())>=k){
  int x=P.back();P.pop_back();Vec N;
  for(int y:P)if(y!=ng[x]&&D[ad[ng[x]][y]])N.push_back(y);
  if(diffs(N,k-1,D))return true;
 }return false;
}
void test(Tri t){
 int a=t[0],b=t[1],c=t[2];
 if(!(code[a]<code[b]&&code[b]<code[c])||!eligible[a]||!eligible[b]||!eligible[c])return;
 if(core[a]+core[b]+core[c]>1)return;
 int ab=ng[ad[a][b]],ac=ng[ad[a][c]],bc=ng[ad[b][c]];
 if(ab==c||core[ab]||core[ac]||core[bc])return;
 if(!(reservoir(t,0).w[0]&1))return;
 ++all;std::array<Vec,4> H;int lower[]={27,27,25,19};
 for(int k=0;k<4;k++){H[k]=items(reservoir(t,5-k));if(int(H[k].size())<lower[k])return;}
 ++card;bool D[Q];std::fill(D,D+Q,true);D[0]=false;
 for(auto& h:H){
  if(h.size()>500)continue;
  int ct[Q]={};for(int x:h){auto row=ad[ng[x]];for(int y:h)++ct[row[y]];}
  int n=0;for(int x=1;x<Q;x++){D[x]&=ct[x]>=9;n+=D[x];}
  if(n<10)return;
 }
 ++swaps;weak.push_back(t);
 Vec A;for(int x=1;x<Q;x++)if(D[x])A.push_back(x);
 nodes=0;if(A.size()>300||diffs(A,10,D))strong.push_back(t);
}
void columns(int n,int hi,int a,int b,int c){
 if(n==7){
  int last=9*val[a][7]+3*val[b][7]+val[c][7];
  if(last<=hi)test({a,b,c});return;
 }
 for(int z=0;z<=hi;z++)columns(n+1,z,a+pw[n]*(z/9),b+pw[n]*(z/3%3),c+pw[n]*(z%3));
}
void expand(const std::vector<Tri>& reps){
 graph.assign((ch3[Q]+63)/64,0);
 for(auto t:reps){
  std::array<int,8> col;
  for(int i=0;i<8;i++)col[i]=9*val[t[0]][i]+3*val[t[1]][i]+val[t[2]][i];
  std::sort(col.begin(),col.end());
  do{
   int a=0,b=0,c=0;for(int i=6;i>=0;i--){
    a=3*a+col[i]/9;b=3*b+col[i]/3%3;c=3*c+col[i]%3;
   }
   auto k=key(a,b,c);graph[k>>6]|=1ULL<<(k&63);
  }while(std::next_permutation(col.begin(),col.end()));
 }
}
int audit(const std::vector<Tri>& reps){
 expand(reps);long long edges=0;for(auto w:graph)edges+=__builtin_popcountll(w);
 int eligible_triples=0,unresolved=0,maxcolors=0;
 for(auto t:reps){
  Vec A;for(int x:items(reservoir(t,1)))if(code[x]>code[t[2]]&&
      edge(x,t[0],t[1])&&edge(x,t[0],t[2])&&edge(x,t[1],t[2]))A.push_back(x);
  int n=A.size();if(n<11)continue;++eligible_triples;
  std::vector<Vec> nb(n);Vec ids(n);
  for(int i=0;i<n;i++){ids[i]=i;for(int j=0;j<i;j++){
   if(edge(t[0],A[i],A[j])&&edge(t[1],A[i],A[j])&&edge(t[2],A[i],A[j])){
    nb[i].push_back(j);nb[j].push_back(i);
   }
  }}
  // Iteratively remove vertices of degree below ten, then properly
  // color the remainder. Any eleven-clique survives every removal.
  Vec degree(n),live(n,1),stack;
  for(int i=0;i<n;i++){degree[i]=nb[i].size();if(degree[i]<10)stack.push_back(i);}
  while(!stack.empty()){
   int i=stack.back();stack.pop_back();if(!live[i])continue;
   live[i]=0;for(int j:nb[i])if(live[j]&&--degree[j]==9)stack.push_back(j);
  }
  std::sort(ids.begin(),ids.end(),[&](int i,int j){return degree[i]>degree[j];});
  Vec col(n,-1),stamp(n+1,-1);int colors=0;
  for(int i:ids)if(live[i]){
   for(int j:nb[i])if(col[j]>=0)stamp[col[j]]=i;
   int c=0;while(stamp[c]==i)c++;col[i]=c;colors=std::max(colors,c+1);
  }
  for(int i=0;i<n;i++)if(live[i])for(int j:nb[i])if(live[j]&&col[i]==col[j])std::abort();
  maxcolors=std::max(maxcolors,colors);unresolved+=colors>=11;
 }
 printf("triple representatives %zu; expanded triples %lld; >=11 candidate points %d; maximum colors after degree peeling %d; unresolved %d\n",
        reps.size(),edges,eligible_triples,maxcolors,unresolved);fflush(stdout);
 return unresolved;
}
int main(){
 int p=1;for(int j=0;j<8;j++,p*=3)pw[j]=p;
 for(int x=0;x<Q;x++){
  int s=0;for(int j=0;j<7;j++){val[x][j]=x/pw[j]%3;s+=val[x][j];}
  val[x][7]=(22-s)%3;code[x]=x+Q*val[x][7];ch2[x]=int64_t(x)*(x-1)/2;
 }
 for(int x=0;x<=Q;x++)ch3[x]=int64_t(x)*(x-1)*(x-2)/6;
 for(int x=0;x<Q;x++)for(int y=0;y<Q;y++){
  int s=0;for(int j=6;j>=0;j--)s=3*s+(val[x][j]+val[y][j])%3;ad[x][y]=s;
 }
 for(int x=0;x<Q;x++)ng[x]=ad[x][x];
 for(int j=0;j<7;j++)U[j]=pw[j];U[7]=0;for(int x:U)core[x]=true;
 std::fill(eligible,eligible+Q,true);
 for(int x:U)for(int y:U)if(x!=y)eligible[ng[ad[x][y]]]=false;
 for(int i=0;i<6561;i++){
  int n=0,w=1;for(int j=0;j<8;j++){int k=i/pw[j]%3;n+=k;if(k==1)w*=2;}
  C[n][i%Q]+=w;
 }
 for(int j=0;j<=8;j++)for(int t=0;t<Q;t++)for(int x=0;x<Q;x++){
  if(!C[15-j][ng[ad[x][t]]])hole[j][t].w[x>>6]|=1ULL<<(x&63);
 }
 columns(0,26,0,0,0);
 printf("independent column enumeration: %lld %lld %lld %zu\n",all,card,swaps,strong.size());fflush(stdout);
 if(all!=208964||card!=16783||swaps!=5733||strong.size()!=1504)return 3;
 if(audit(weak))return audit(strong)!=0;
}
'''
with tempfile.TemporaryDirectory() as td:
    path, exe = Path(td)/"audit.cpp", Path(td)/"audit"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(path), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True)
```
