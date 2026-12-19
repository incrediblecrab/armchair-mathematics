```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import os, shutil, subprocess, tempfile
import numpy as np
import sympy as sp

# Resume the 12-ordinary-line branch. Precompute the 8! permutation DAG:
# after the exceptional four-edge event, or throughout the 2+2 case,
# only two disjoint increasing adjacent swaps per event are possible.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
using P=array<int,8>;
constexpr int M=101;
int ei[8][8],ep[28][2],ti[8][8][8],fac[9],iv[M],row[784][7][35];
struct Move {int to,e,f;};
vector<Move> moves[40320];
bool can[40320];
vector<U> active[13];
array<int,12> h;
int special[4],type4,gap;
long long visits,leaves,ranks[36];
set<array<int,17>> unresolved;
int rk(const P& p){
 int seen=0,r=0;
 for(int i=0;i<7;i++){
  int x=p[i];
  r+=(x-__builtin_popcount(seen&((1<<x)-1)))*fac[7-i];
  seen|=1<<x;
 }
 return r;
}
void partitions(int k,P &v,int n){
 if(k==8){
  int size[8]={};U m=0;
  for(int i=0;i<8;i++){
   if(++size[v[i]]>6)return;
   for(int j=0;j<i;j++)if(v[i]==v[j])m|=1u<<ei[i][j];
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
 for(int i=1;i<M;i++)for(int j=1;j<M;j++)if(i*j%M==1)iv[i]=j;
 int k=0;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
  ep[k][0]=i;ep[k][1]=j;ei[i][j]=ei[j][i]=k++;
 }
 k=0;
 for(int i=1;i<8;i++)for(int j=i+1;j<8;j++)for(int l=j+1;l<8;l++)ti[i][j][l]=k++;
 for(int e=0;e<28;e++)for(int f=e+1;f<28;f++)for(int l=1;l<8;l++)
  for(int a=0;a<2;a++)for(int b=0;b<2;b++){
   int i=ep[e][a],j=ep[f][b];
   if(!i||!j||i==j||i==l||j==l)continue;
   array<int,3> t={i,j,l};sort(t.begin(),t.end());
   int neg=((i>j)+(i>l)+(j>l)+a+b)&1;
   row[28*e+f][l-1][ti[t[0]][t[1]][t[2]]]+=neg?-1:1;
  }
 P p={7,6,5,4,3,2,1,0};
 can[40319]=true;
 for(int r=40318;r>=0;r--){
  prev_permutation(p.begin(),p.end());
  for(int i=0;i<7;i++)if(p[i]<p[i+1])
   for(int j=i+2;j<7;j++)if(p[j]<p[j+1]){
    int e=ei[p[i]][p[i+1]],f=ei[p[j]][p[j+1]];
    swap(p[i],p[i+1]);swap(p[j],p[j+1]);
    int s=rk(p);
    if(can[s])moves[r].push_back({s,min(e,f),max(e,f)});
    swap(p[i],p[i+1]);swap(p[j],p[j+1]);
   }
  can[r]=!moves[r].empty();
 }
 p.fill(0);partitions(1,p,1);
}
int rank3(){
 int basis[35][35]={},rank=0;
 for(int w:h)for(int k=0;k<7;k++){
  int t[35];
  for(int a=0;a<35;a++)t[a]=(row[w][k][a]+M)%M;
  for(int j=0;j<35;j++)if(t[j]){
   if(!basis[j][j]){
    for(int a=j;a<35;a++)basis[j][a]=t[a]*iv[t[j]]%M;
    if(++rank==35)return rank;
    break;
   }
   int b=M-t[j];
   for(int a=j;a<35;a++)t[a]=(t[a]+b*basis[j][a])%M;
  }
 }
 return rank;
}
void dfs(int perm,int d,int step){
 visits++;
 if(perm==40319){
  if(d!=12)abort();
  leaves++;
  int r=rank3();ranks[r]++;
  if(r<35){
   array<int,17> key;
   key[0]=type4;copy(special,special+4,key.begin()+1);
   if(type4==4)sort(key.begin()+1,key.begin()+5);
   else if(key[1]*28+key[2]>key[3]*28+key[4]){
    swap(key[1],key[3]);swap(key[2],key[4]);
   }
   copy(h.begin(),h.end(),key.begin()+5);
   sort(key.begin()+5,key.end());
   unresolved.insert(key);
  }
  return;
 }
 bool exc=type4==2 && step==gap+1;
 for(auto mv:moves[perm]){
  int e=mv.e,f=mv.f;
  if(exc){
   special[2]=e;special[3]=f;
   dfs(mv.to,d,step+1);
  }else if(d<12){
   vector<U> &v=active[d+1];v.clear();
   for(U m:active[d])if(!(((m>>e)^(m>>f))&1u))v.push_back(m);
   if(d<5||covers(v)){
    h[d]=28*e+f;dfs(mv.to,d+1,step+1);
   }
  }
 }
}
int main(){
 init();
 for(type4=2;type4<=4;type4+=2)for(gap=0;gap<=(type4==2?6:0);gap++){
  visits=leaves=0;fill(ranks,ranks+36,0);
  for(int m=1;m<128;m++){
   P p;int k=0;
   for(int l=0;l<8;){
    int r=l;while(m&(1<<r))r++;
    for(int i=l;i<=r;i++){
     p[i]=l+r-i;
     for(int j=i+1;j<=r;j++){if(k<4)special[k]=ei[i][j];k++;}
    }
    l=r+1;
   }
   if(k!=type4||!can[rk(p)])continue;
   if(k==2 && special[0]>special[1])swap(special[0],special[1]);
   dfs(rk(p),0,1);
  }
  cout<<"case "<<type4<<" gap "<<gap<<" visits "<<visits<<" completions "<<leaves<<" ranks";
  for(int i=0;i<=35;i++)if(ranks[i])cout<<" "<<i<<":"<<ranks[i];
  cout<<"\n";
 }
 for(auto &key:unresolved){cout<<"P";for(int x:key)cout<<" "<<x;cout<<"\n";}
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"lights12.cpp")
    with open(path,"w") as f: f.write(src)
    exe=os.path.join(td,"lights12")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    text=subprocess.check_output([exe],text=True)
raw=[]
for line in text.splitlines():
    if line.startswith("P "):
        raw.append(tuple(map(int,line.split()[1:])))
    else:
        print(line,flush=True)
print("Distinct marked patterns of modular rank <35:",len(raw),flush=True)

# Exact S8 reduction, minimizing the marked exception first. Only the
# permutations attaining its minimum can minimize the ordinary pairs.
from itertools import permutations
E=list(combinations(range(8),2))
ei={e:i for i,e in enumerate(E)}
if raw:
    act=np.array([[ei[tuple(sorted((p[i],p[j])))] for i,j in E]
                  for p in permutations(range(8))],dtype=np.int16)
@lru_cache(None)
def stabilizing(t,ex):
    v=act[:,ex].astype(np.int32)
    if t==4:
        v.sort(axis=1)
    else:
        v=v.reshape(-1,2,2)
        v.sort(axis=2)
        w=v[:,:,0]*28+v[:,:,1]
        w.sort(axis=1)
        v=np.column_stack((w[:,0]//28,w[:,0]%28,w[:,1]//28,w[:,1]%28))
    code=v@np.array([28**3,28**2,28,1],dtype=np.int32)
    ix=np.flatnonzero(code==code.min())
    return tuple(map(int,v[ix[0]])),ix

classes=Counter()
for t,*data in raw:
    ex,ix=stabilizing(t,tuple(data[:4]))
    w=np.array(data[4:])
    a=act[np.ix_(ix,w//28)]
    b=act[np.ix_(ix,w%28)]
    c=np.minimum(a,b)*28+np.maximum(a,b)
    c.sort(axis=1)
    best=c[np.lexsort(c[:,::-1].T)[0]]
    classes[t,ex,tuple(map(int,best))]+=1
print("S8 classes of modular survivors:",len(classes),flush=True)

# Rational follow-up: full rank, or any forbidden forced spatial
# parallelism, excludes a marked pattern. The cap of six sites per
# affine plane ensures the eight lights must span R^3. If two distinct
# projected colors are forced parallel in R^3 the quotient is impossible.
T=list(combinations(range(1,8),3))
ti={v:i for i,v in enumerate(T)}
@lru_cache(None)
def D(e,f):
    A=sp.zeros(7,35)
    for k in range(1,8):
        for s,i in enumerate(E[e]):
            for t,j in enumerate(E[f]):
                if i*j==0 or len({i,j,k})!=3:continue
                a=ti[tuple(sorted((i,j,k)))]
                A[k-1,a]+=(-1)**(s+t+(i>j)+(i>k)+(j>k))
    return A

stats=Counter()
residual=[]
for ix,((t,ex,pairs),multiplicity) in enumerate(classes.items()):
    if ix>=300:
        stats['not rationally tested (class cap)']+=1
        continue
    req=[divmod(w,28) for w in pairs]
    L=sp.Matrix.vstack(*(D(e,f) for e,f in req)).nullspace()
    if not L:
        stats['rank 35 over Q']+=1
        continue
    K=sp.Matrix.hstack(*L)
    groups=([ex] if t==4 else [ex[:2],ex[2:]])+req
    color={e:i for i,g in enumerate(groups) for e in g}
    assert sorted(color)==list(range(28))
    bad=next(((e,f) for e,f in combinations(range(28),2)
              if color[e]!=color[f] and (D(e,f)*K).is_zero_matrix),None)
    if bad:
        stats['forbidden spatial parallelism']+=1
    else:
        stats['unresolved',K.cols]+=1
        residual.append((t,ex,req,K.cols,multiplicity))
print("Rational tests, counts in S8 classes:",dict(stats),flush=True)
for x in residual[:12]:
    print("remaining: exception type, edges, required pairs, nullity, labeled frequency",x)
```
