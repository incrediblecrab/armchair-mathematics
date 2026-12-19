```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def refl(t):
    return tuple(t[-1]-x for x in reversed(t))

def canon(t):
    g = gcd(*(x-t[0] for x in t))
    u = tuple((x-t[0])//g for x in t)
    return min(u,refl(u))

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

P = sorted({canon((0,*c)) for c in combinations(range(1,19),4)})
single = [(0,1,2,4,5),(0,1,3,4,6),(0,1,3,9,10),
          (0,1,3,9,14),(0,1,6,7,9),(0,2,8,9,13)]
bounds = {1:1,2:2,3:3,4:3,5:4,
          **{n:sum(sq(1+24*i) for i in range(n)) for n in range(6,53)}}
threshold = [max(n for n,v in bounds.items() if v<k) for k in range(4,14)]
# For a required singleton class p, forbid all embeddings of every
# other short class. Intersect with the exact small-window upper
# bounds in every residue class of every dilation. Enumerate all
# resulting supports, deduplicating overlaps between the two seeds.
lines = [" ".join(map(str,threshold)),str(len(P))]
for p in P:
    L = sorted({sum(1<<(a+d*x) for x in u) for u in (p,refl(p))
                for d in range(1,56//p[-1]+1) for a in range(57-d*p[-1])})
    lines.append(" ".join(map(str,[len(L),*L])))
lines.append(" ".join(str(P.index(p)) for p in single))
src = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
using U=uint64_t;
struct Bound{U m;int cap;};
const U ALL=(U(1)<<57)-1;
int ch[58][5],pts[14]; U ban[400000],rows[3],cols[3];
std::vector<Bound> local[57];std::vector<std::vector<U>> emb;
std::set<U> result;
U bit(int i){return U(1)<<i;}
int low(U m){return __builtin_ctzll(m);}
int pop(U m){return __builtin_popcountll(m);}
void sw(int&a,int&b){if(a>b)std::swap(a,b);}
int id(int a,int b,int c,int d){
 sw(a,b);sw(c,d);sw(a,c);sw(b,d);sw(b,c);
 return a+ch[b][2]+ch[c][3]+ch[d][4];
}
void mark(U m,bool set){
 for(U z=m;z;z&=z-1){
  U r=z&-z,t=m^r;int v[4];
  for(int&i:v){i=low(t);t&=t-1;}
  U&B=ban[id(v[0],v[1],v[2],v[3])];
  if(set)B|=r;else B&=~r;
 }
}
U extend(int n,int x,U m,U av){
 for(auto b:local[x])if(pop(m&b.m)==b.cap)av&=~b.m;
 for(int i=0;i<n;++i)for(int j=0;j<i;++j)for(int k=0;k<j;++k)
  av&=~ban[id(x,pts[i],pts[j],pts[k])];
 pts[n]=x;return av&~bit(x);
}
void dfs(int n,U m,U av){
 if(n==13){result.insert(m);return;}
 while(pop(av)>=13-n){
  int x=low(av);av&=av-1;U mm=m|bit(x);
  U nxt=extend(n,x,mm,av);
  dfs(n+1,mm,nxt);
 }
}
int main(){
 int th[10];for(int&i:th)if(std::scanf("%d",&i)!=1)return 1;
 int N;if(std::scanf("%d",&N)!=1)return 1;
 for(int i=0;i<58;++i){
  ch[i][0]=1;
  if(i)for(int j=1;j<=4;++j)ch[i][j]=ch[i-1][j-1]+ch[i-1][j];
 }
 for(int x=0;x<57;++x){rows[x%3]|=bit(x);cols[x/19]|=bit(x);}
 for(int k=4;k<=13;++k)for(int d=1;(k-1)*d<=56;++d)
  for(int a=0;a+(k-1)*d<=56;++a){
   U m=0;for(int j=0;j<th[k-4] && a+j*d<=56;++j)m|=bit(a+j*d);
   for(U z=m;z;z&=z-1)local[low(z)].push_back({m,k-1});
  }
 emb.resize(N);
 for(int i=0;i<N;++i){
  int n;if(std::scanf("%d",&n)!=1)return 2;
  while(n--){
   unsigned long long m;if(std::scanf("%llu",&m)!=1)return 2;
   emb[i].push_back(m);mark(m,true);
  }
 }
 int p;
 while(std::scanf("%d",&p)==1){
  result.clear();std::set<U> seeds;std::vector<U> r,c;
  for(U t:emb[p]){
   mark(t,false);
   for(int j=0;j<3;++j){
    if(!(t&~rows[j]))r.push_back(t);
    if(!(t&~cols[j]))c.push_back(t);
   }
  }
  for(U a:r)for(U b:c)seeds.insert(a|b|1);
  for(U seed:seeds){
   U av=ALL,m=0;int n=0;
   for(U t=seed;t;t&=t-1){
    int x=low(t);
    if(!(av&bit(x))){n=-1;break;}
    m|=bit(x);av=extend(n++,x,m,av);
   }
   if(n>=0)dfs(n,m,av);
  }
  std::printf("%d %zu %llu\n",p,result.size(),
              (unsigned long long)(result.empty()?0:*result.begin()));
  for(U t:emb[p])mark(t,true);
 }
}
"""
with TemporaryDirectory() as td:
    source,exe=Path(td)/"singleton.cpp",Path(td)/"singleton"
    source.write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17","-march=native",
                    str(source),"-o",str(exe)],check=True)
    data=subprocess.check_output([str(exe)],input="\n".join(lines).encode(),timeout=210)

def ctors(t):
    _,b,c,d=t
    B,C=b*(d-c),c*(d-b)
    u,v=F(b*c),F(b*c*d)
    x,y=u,v
    for _ in range(2,9):
        if x==u and y==-v: return True
        m=(3*x*x+2*(B+C)*x+B*C)/(2*y) if x==u else (y-v)/(x-u)
        w=m*m-B-C-x-u
        x,y=w,m*(x-w)-y
    return False

# The eighteen extra positive-rank quartets from turn 14 all have
# reflection-symmetric offsets. List their gap parameters explicitly.
extra={(1,7),(1,10),(1,11),(1,12),(1,14),(1,17),(2,5),(2,9),(3,10),
       (3,13),(3,14),(4,11),(4,13),(5,7),(5,9),(6,7),(7,10),(7,11)}
def rankzero(t):
    _,b,c,d=t
    return ctors(t) and not (d==b+c and (b,c) in extra)

for line in data.splitlines():
    i,n,m=map(int,line.split())
    p=P[i]
    S=tuple(j for j in range(57) if m>>j&1)
    if S:
        C=Counter(u for t in combinations(S,5) if (u:=canon(t))[-1]<=18)
        assert len(S)==13 and set(C)=={p}
        for d in range(1,19):
            for r in range(d):
                t=[(j-r)//d for j in S if j%d==r]
                for h,a in enumerate(t):
                    for j in range(h+3,len(t)):
                        length=1+t[j]-a
                        assert length>52 or j-h+1<=bounds[length]
    zeros=sorted({canon(t) for t in combinations(p,4) if rankzero(canon(t))})
    h=p[-1]
    L=set()
    for q in range(1,10001):
        v=h*q
        for f in range(1,isqrt(v)+1):
            if v%f or (v//f-f)%2: continue
            x=(v//f-f)//2
            if gcd(x,q)!=1: continue
            for a,Q in ((x*x,q),(x*x+v,-q)):
                if all(sq(a+j*Q) for j in p): L.add((a,Q))
    print("Sole short class:",p,"translated supports after all small-window bounds:",n,
          "rank-zero quartet classes:",zeros,"bounded primitive directions:",sorted(L))
    if S: print("  Witness:",S,"actual short subsets:",
                [t for t in combinations(S,5) if canon(t)==p])
```
