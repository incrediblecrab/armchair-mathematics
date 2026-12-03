```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def reflect(t):
    return tuple(t[-1]-x for x in reversed(t))

@lru_cache(None)
def norm(t):
    g = gcd(*t)
    u = tuple(x//g for x in t)
    return min(u, reflect(u))

def canon(t):
    return norm(tuple(x-t[0] for x in t))

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def add(P,T,B,C):
    if P is None: return T
    if T is None: return P
    x,y=P; u,v=T
    if x==u and y==-v: return None
    m=(3*x*x+2*(B+C)*x+B*C)/(2*y) if x==u else (y-v)/(x-u)
    w=m*m-B-C-x-u
    return w,m*(x-w)-y

def infinite(P,B,C):
    P2=add(P,P,B,C)
    P3=add(P2,P,B,C)
    P4=add(P2,P2,B,C)
    return add(P3,P3,B,C) is not None and add(P4,P4,B,C) is not None

# Check whether apparent survivors secretly contain a LONG quartet
# already susceptible to a rank-zero classification. Pessimistically
# forbid any quartet lacking a certified point of infinite order.
quartets={norm((0,b,c,h)) for h in range(3,57) for b,c in combinations(range(1,h),2)}
positive={}
constant_torsion=set()
for t in sorted(quartets):
    _,b,c,h=t
    B,C=b*(h-c),c*(h-b)
    P=F(b*c),F(b*c*h)
    if infinite(P,B,C):
        positive[t]=P
        continue
    constant_torsion.add(t)
    for s in (1,2,3):
        ss=s*s
        found=False
        for ns in (range(1,10001),range(-C*ss+1,-B*ss)):
            for n in ns:
                if gcd(n,s)!=1: continue
                z=n*(n+B*ss)*(n+C*ss)
                if z<=0 or not square(z): continue
                P=F(n,ss),F(isqrt(z),s**3)
                if infinite(P,B,C):
                    positive[t]=P
                    found=True
                    break
            if found: break
        if found: break
unresolved=quartets-positive.keys()
print("Quartets through span 56 / positive rank / not certified positive:",
      len(quartets),len(positive),len(unresolved),flush=True)

P5={norm((0,*c)) for c in combinations(range(1,19),4)}
@lru_cache(None)
def j4(t):
    a,b,c,x=t
    z=F((x-a)*(b-c),(x-c)*(b-a))
    return 256*(1-z+z*z)**3/(z*z*(1-z)**2)
def sig(p):
    return tuple(sorted(j4(canon(t)) for t in combinations(p,4)))
shortsig={sig(p) for p in P5 if p[-1]<18}
nonempty=set()
for q in range(1,10001):
    n=18*q
    for f in range(1,isqrt(n)+1):
        if n%f or (n//f-f)%2: continue
        x=(n//f-f)//2
        if gcd(x,q)!=1: continue
        for c in combinations([j for j in range(1,18) if square(x*x+j*q)],3):
            if gcd(18,*c)==1: nonempty.add(norm((0,*c,18)))
allowed={p for p in P5 if p[-1]==18 and sig(p) not in shortsig and p not in nonempty
         and all(canon(t) not in constant_torsion for t in combinations(p,4))}
assert len(allowed)==119
def key(p):
    return min(sum(1<<(j-1) for j in t[1:-1]) for t in (p,reflect(p)))

bounds={1:1,2:2,3:3,4:3,5:4,**{n:sum(square(1+24*j) for j in range(n)) for n in range(6,53)}}
threshold=[max(n for n,v in bounds.items() if v<k) for k in range(4,14)]
bad=[(b,c,h) for h in range(3,57) for b,c in combinations(range(1,h),2)
     if norm((0,b,c,h)) in unresolved]
src=r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
using U=uint64_t;
U win[57][15],small[57][19][10],sample[716];
int x[13],th[10],hist[716]; bool good[1<<17],bad[57][57][57];
U bit(int i){return U(1)<<i;}
void visit(int i,U m){
  if(i==13){
    int n=0;
    for(int a=0;a<10;++a)for(int b=a+1;b<11;++b)
      for(int c=b+1;c<12;++c)for(int d=c+1;d<13;++d)
        n+=bad[x[b]-x[a]][x[c]-x[a]][x[d]-x[a]];
    if(!hist[n]++)sample[n]=m;
    return;
  }
  int j=12-i,lo=x[i-1]+1,hi=56-18*(j/4)-(j%4);
  if(i>=4)lo=std::max(lo,x[i-4]+18);
  for(int e=lo;e<=hi;++e){
    bool ok=true;
    for(int d=1;3*d<=e && ok;++d)
      for(int k=4;k<=i+1 && (k-1)*d<=e && ok;++k)
        if(__builtin_popcountll(m&small[e][d][k-4])>=k-1)ok=false;
    for(int d=1;4*d<=e && ok;++d){
      U z=m&win[e][d];
      int n=__builtin_popcountll(z);
      if(n>=4)ok=false;
      if(n!=3 || 18*d>e || !(m&bit(e-18*d)))continue;
      int k=0,r=0;
      while(z){
        int h=(e-__builtin_ctzll(z))/d;
        k|=1<<(h-1);r|=1<<(17-h);z&=z-1;
      }
      if(!good[std::min(k,r)])ok=false;
    }
    if(ok){x[i]=e;visit(i+1,m|bit(e));}
  }
}
int main(){
  for(int&i:th)if(std::scanf("%d",&i)!=1)return 1;
  int n,v,b,c,h;
  std::scanf("%d",&n);
  while(n--){std::scanf("%d",&v);good[v]=true;}
  std::scanf("%d",&n);
  while(n--){std::scanf("%d%d%d",&b,&c,&h);bad[b][c][h]=true;}
  for(int e=0;e<=56;++e){
    for(int d=1;d<=14;++d)
      for(int j=1;j<=17 && j*d<=e;++j)win[e][d]|=bit(e-j*d);
    for(int d=1;3*d<=e;++d)for(int k=0;k<10;++k)
      for(int j=1;j<th[k] && j*d<=e;++j)small[e][d][k]|=bit(e-j*d);
  }
  visit(1,1);
  for(int n=0;n<716;++n)if(hist[n])
    std::printf("%d %d %llu\n",n,hist[n],(unsigned long long)sample[n]);
}
"""
with TemporaryDirectory() as td:
    source,exe=Path(td)/"coverage.cpp",Path(td)/"coverage"
    source.write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++17","-O3","-march=native",
                    str(source),"-o",str(exe)],check=True)
    inputs=[*threshold,len(allowed),*map(key,allowed),len(bad),*(j for t in bad for j in t)]
    data=subprocess.check_output([str(exe)],input=" ".join(map(str,inputs)).encode(),timeout=160)
rows=[tuple(map(int,l.split())) for l in data.splitlines()]
assert sum(n for k,n,m in rows)==6242
print("Histogram (# quartets not certified positive : # turn-15 supports):",
      [(k,n) for k,n,m in rows])
k,n,m=rows[0]
S=tuple(i for i in range(57) if m>>i&1)
short=Counter(p for t in combinations(S,5) if (p:=canon(t))[-1]<=18)
U=Counter(canon(t) for t in combinations(S,4) if canon(t) in unresolved)
assert len(S)==13 and short.keys()<=allowed and sum(U.values())==k
print("Best support:",S,"; every short class:",sorted(short.items()))
print("Quartets still susceptible to rank-zero exclusion:",sorted(U.items()))
```
