```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import os, shutil, subprocess, tempfile
import numpy as np
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ

# Eleven ordinary planes through a doubled color use 22 light-light
# edges. The six remaining LL edges occur in groups of even size.
# Enumerate 2+2+2, 4+2 and 6. With three equal exceptions, rotation and
# reversal of the half-turn allow the three ordinary gap lengths to be
# sorted. For 4+2, start at 4 and choose the shorter adjacent gap.
# An exceptional group reverses arbitrary disjoint increasing blocks;
# in particular, it need NOT be a matching of the projected lights.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using P=array<int,8>;
using U=uint32_t;
int ed[8][8],ep[28][2],fac[9],tri[8][8][8],iv[101];
int detrow[784][7][35],invlen[40320];
struct Move {int to; U edges;};
vector<Move> mv[3][40320];
vector<U> active[12];
array<int,11> h;
array<U,3> exc;
vector<int> schedule;
bool reachable[15][40320];
set<array<U,14>> residual;
long long visits,leaves,ranks[36];

int rk(const P& p){
 int seen=0,r=0;
 for(int i=0;i<7;i++){
  int x=p[i];r+=(x-__builtin_popcount(seen&((1<<x)-1)))*fac[7-i];
  seen|=1<<x;
 }
 return r;
}
void partitions(int k,P &v,int n){
 if(k==8){
  int size[8]={};U m=0;
  for(int i=0;i<8;i++){
   if(++size[v[i]]>6)return;
   for(int j=0;j<i;j++)if(v[i]==v[j])m|=1u<<ed[i][j];
  }
  if(__builtin_popcount(m)>=2)active[0].push_back(m);
  return;
 }
 for(int j=0;j<=n;j++){v[k]=j;partitions(k+1,v,max(n,j+1));}
}
bool covers(const vector<U>& ids){
 U s[28]={};
 for(U m:ids)for(U t=m;t;t&=t-1)s[__builtin_ctz(t)]|=m;
 for(U t:s)if(t!=(1u<<28)-1)return false;
 return true;
}
void init(){
 fac[0]=1;for(int i=1;i<=8;i++)fac[i]=fac[i-1]*i;
 for(int i=1;i<101;i++)for(int j=1;j<101;j++)if(i*j%101==1)iv[i]=j;
 int k=0;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
  ep[k][0]=i;ep[k][1]=j;ed[i][j]=ed[j][i]=k++;
 }
 k=0;
 for(int i=1;i<8;i++)for(int j=i+1;j<8;j++)for(int l=j+1;l<8;l++)tri[i][j][l]=k++;
 for(int e=0;e<28;e++)for(int f=e+1;f<28;f++)for(int l=1;l<8;l++)
  for(int a=0;a<2;a++)for(int b=0;b<2;b++){
   int i=ep[e][a],j=ep[f][b];
   if(!i||!j||i==j||i==l||j==l)continue;
   array<int,3> t={i,j,l};sort(t.begin(),t.end());
   int neg=((i>j)+(i>l)+(j>l)+a+b)&1;
   detrow[28*e+f][l-1][tri[t[0]][t[1]][t[2]]]+=neg?-1:1;
  }
 P p={0,1,2,3,4,5,6,7},rv[128];int ecount[128]={};
 for(int m=1;m<128;m++)for(int l=0;l<8;){
  int r=l;while(m&(1<<r))r++;
  for(int i=l;i<=r;i++)rv[m][i]=l+r-i;
  ecount[m]+=(r-l)*(r-l+1)/2;l=r+1;
 }
 int rank=0;
 do{
  int asc=0,ninv=0;
  for(int i=0;i<8;i++){
   if(i<7&&p[i]<p[i+1])asc|=1<<i;
   for(int j=0;j<i;j++)ninv+=p[j]>p[i];
  }
  invlen[rank]=ninv;
  if(!(ninv%2))for(int m=asc;m;m=(m-1)&asc){
   int n=ecount[m];if(n!=2&&n!=4&&n!=6)continue;
   P q;U u=0;
   for(int i=0;i<8;i++){
    q[i]=p[rv[m][i]];
    for(int j=i+1;j<8&&rv[m][j]<rv[m][i];j++)u|=1u<<ed[p[i]][p[j]];
   }
   mv[n/2-1][rank].push_back({rk(q),u});
  }
  rank++;
 }while(next_permutation(p.begin(),p.end()));
 p.fill(0);partitions(1,p,1);
}
int rank3(){
 int basis[35][35]={},rank=0;
 for(int w:h)for(int k=0;k<7;k++){
  int t[35];
  for(int a=0;a<35;a++)t[a]=(detrow[w][k][a]+101)%101;
  for(int j=0;j<35;j++)if(t[j]){
   if(!basis[j][j]){
    for(int a=j;a<35;a++)basis[j][a]=t[a]*iv[t[j]]%101;
    if(++rank==35)return rank;
    break;
   }
   int b=101-t[j];
   for(int a=j;a<35;a++)t[a]=(t[a]+b*basis[j][a])%101;
  }
 }
 return rank;
}
void dfs(int perm,int step,int d,int nEx){
 visits++;
 if(perm==40319){
  if(d!=11 || step!=(int)schedule.size())abort();
  leaves++;int r=rank3();ranks[r]++;
  if(r<35){
   array<U,14> key{};
   copy(exc.begin(),exc.begin()+nEx,key.begin());sort(key.begin(),key.begin()+3);
   copy(h.begin(),h.end(),key.begin()+3);sort(key.begin()+3,key.end());
   residual.insert(key);
  }
  return;
 }
 int event=schedule[step],typ=(event?event:2)/2-1;
 for(auto g:mv[typ][perm]){
  if(!reachable[step+1][g.to])continue;
  if(event){exc[nEx]=g.edges;dfs(g.to,step+1,d,nEx+1);continue;}
  int e=__builtin_ctz(g.edges),f=__builtin_ctz(g.edges&(g.edges-1));
  auto &v=active[d+1];v.clear();
  for(U m:active[d])if(!(((m>>e)^(m>>f))&1u))v.push_back(m);
  if(d<5||covers(v)){
   h[d]=28*e+f;dfs(g.to,step+1,d+1,nEx);
  }
 }
}
void run(vector<int> ex,vector<int> gaps){
 schedule.clear();
 for(int i=0;i<(int)ex.size();i++){
  schedule.push_back(ex[i]);schedule.insert(schedule.end(),gaps[i],0);
 }
 int L=schedule.size(),ni=28;
 reachable[L][40319]=true;
 for(int i=L-1;i>=0;i--){
  int n=schedule[i]?schedule[i]:2;ni-=n;
  for(int r=0;r<40320;r++)if(invlen[r]==ni){
   bool ok=false;
   for(auto g:mv[n/2-1][r])if(reachable[i+1][g.to]){ok=true;break;}
   reachable[i][r]=ok;
  }
 }
 visits=leaves=0;fill(ranks,ranks+36,0);
 if(reachable[0][0])dfs(0,0,0,0);
 cout<<"events";for(int a:ex)cout<<" "<<a;
 cout<<" gaps";for(int a:gaps)cout<<" "<<a;
 cout<<" visits "<<visits<<" leaves "<<leaves<<" ranks";
 for(int i=0;i<=35;i++)if(ranks[i])cout<<" "<<i<<":"<<ranks[i];
 cout<<"\n";
}
int main(){
 init();
 run({6},{11});
 for(int a=0;2*a<=11;a++)run({4,2},{a,11-a});
 for(int a=0;3*a<=11;a++)for(int b=a;a+2*b<=11;b++)run({2,2,2},{a,b,11-a-b});
 for(auto &key:residual){cout<<"P";for(U x:key)cout<<" "<<x;cout<<"\n";}
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"eleven.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"eleven")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    text=subprocess.check_output([exe],text=True)
raw=[]
for line in text.splitlines():
    if line.startswith("P "):raw.append(tuple(map(int,line.split()[1:])))
    else:print(line,flush=True)
print("Distinct marked rank-deficient patterns:",len(raw),flush=True)

# Canonicalize first on the uncolored six-edge exceptional graph.
# Unlike canonicalizing each coloring separately, this requires a full
# S8 scan only once per labeled exceptional graph.
E=list(combinations(range(8),2))
ei={e:i for i,e in enumerate(E)}
if raw:
    act=np.array([[ei[tuple(sorted((p[i],p[j])))] for i,j in E]
                  for p in permutations(range(8))],dtype=np.int16)
def edges(mask):return [i for i in range(28) if mask>>i&1]
@lru_cache(maxsize=256)
def first(mask):
    vals=act[:,edges(mask)].copy()
    vals.sort(axis=1)
    ix=np.arange(len(act))
    for j in range(6):
        w=vals[ix,j]
        ix=ix[w==w.min()]
    return ix
def canonical(v):
    ex=[w for w in v[:3] if w]
    A=act[first(sum(ex))]
    ex2=np.array([np.sum(np.left_shift(np.int64(1),A[:,edges(w)].astype(np.int64)),axis=1)
                  for w in ex]).T
    ex2.sort(axis=1)
    w=np.array(v[3:])
    a,b=A[:,w//28],A[:,w%28]
    cols=np.minimum(a,b)*28+np.maximum(a,b)
    cols.sort(axis=1)
    allcols=np.column_stack((ex2,cols))
    ix=np.arange(len(A))
    for col in allcols.T:
        t=col[ix];ix=ix[t==t.min()]
        if len(ix)==1:break
    return tuple(map(int,ex2[ix[0]])),tuple(map(int,cols[ix[0]]))
classes=Counter(canonical(v) for v in raw)
print("Marked S8 classes:",len(classes),flush=True)

T={t:i for i,t in enumerate(combinations(range(1,8),3))}
@lru_cache(None)
def rows(e,f):
    out=[]
    for k in range(1,8):
        v=[0]*35
        for a,i in enumerate(E[e]):
            for b,j in enumerate(E[f]):
                if not i*j or len({i,j,k})!=3:continue
                v[T[tuple(sorted((i,j,k)))]]+=(-1)**(a+b+(i>j)+(i>k)+(j>k))
        out.append(v)
    return out
stats=Counter()
openclasses=[]
for (ex,w),mult in classes.items():
    pairs=[divmod(t,28) for t in w]
    rr=[r for e,f in pairs for r in rows(e,f)]
    K=DomainMatrix.from_list(rr,ZZ).nullspace().to_list()
    if not K:
        stats['rank 35 over Q']+=1
        continue
    groups=[edges(g) for g in ex]+pairs
    color={e:i for i,g in enumerate(groups) for e in g}
    assert sorted(color)==list(range(28))
    # Multiply all seven signed-volume rows by each rational null vector.
    # Work with native integer dot products instead of symbolic expressions.
    K=np.array(K,dtype=object)
    K=np.vectorize(int,otypes=[object])(K)
    bad=next(((e,f) for e,f in combinations(range(28),2) if color[e]!=color[f]
              and not np.any(K @ np.array(rows(e,f),dtype=object).T)),None)
    if bad:stats['forced wrong projected color']+=1
    else:
        stats['open',len(K)]+=1
        openclasses.append((ex,w,mult,len(K)))
print("Exact outcomes in marked S8 classes:",dict(stats),flush=True)
for ex,w,m,n in openclasses[:20]:
    print("open: exceptional groups, ordinary pairs, labeled multiplicity, nullity:",
          [edges(a) for a in ex],[divmod(a,28) for a in w],m,n)
```
