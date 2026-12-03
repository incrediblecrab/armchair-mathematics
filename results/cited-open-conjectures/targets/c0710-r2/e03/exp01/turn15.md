```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def reflect(t):
    return tuple(t[-1]-x for x in reversed(t))

def canon(t):
    g = gcd(*(x-t[0] for x in t))
    u = tuple((x-t[0])//g for x in t)
    return min(u, reflect(u))

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

P = sorted({canon((0,*c)) for c in combinations(range(1,19),4)})
P18 = {p for p in P if p[-1]==18}

# Even grant classification of every class with the same five quartet
# j-invariants as a shorter pattern. This overestimates projective transfer.
@lru_cache(None)
def quartet_j(t):
    a,b,c,x=t
    z=F((x-a)*(b-c),(x-c)*(b-a))
    return 256*(1-z+z*z)**3/(z*z*(1-z)**2)

def sig(p):
    return tuple(sorted(quartet_j(canon(t)) for t in combinations(p,4)))

small_sigs={sig(p) for p in P if p[-1]<18}
transfer={p for p in P18 if sig(p) in small_sigs}

# Ban even the possibly rank-zero quartets: if the constant-section
# point is torsion, do not require proof of rank zero before banning.
@lru_cache(None)
def torsion_possible(t):
    _,b,c,d=t
    B,C=b*(d-c),c*(d-b)
    x,y=F(b*c),F(b*c*d)
    u,v=x,y
    for _ in range(2,9):
        if x==u and y==-v:
            return True
        m=((3*x*x+2*(B+C)*x+B*C)/(2*y) if x==u else (y-v)/(x-u))
        w=m*m-B-C-x-u
        x,y=w,m*(x-w)-y
    return False

rankban={p for p in P18 if any(torsion_possible(canon(t)) for t in combinations(p,4))}
nonempty=set()
for q in range(1,10001):
    n=18*q
    for f in range(1,isqrt(n)+1):
        if n%f or (n//f-f)%2:
            continue
        x=(n//f-f)//2
        if gcd(x,q)!=1:
            continue
        for c in combinations([j for j in range(1,18) if sq(x*x+j*q)],3):
            if gcd(18,*c)==1:
                nonempty.add(canon((0,*c,18)))
allowed=sorted(P18-(transfer|rankban|nonempty))
print("Span-18 classes:",len(P18),"shorter-signature ban:",len(transfer),
      "potential-rank-zero ban:",len(rankban),"known-point ban:",len(nonempty),
      "remaining after union:",len(allowed),flush=True)

def key(p):
    return min(sum(1<<(j-1) for j in v[1:-1]) for v in (p,reflect(p)))

# For k selected offsets in an affine subwindow, forbid all window
# lengths n<=52 with known upper bound Q(n)<k. Only the longest
# such n is needed, allowing the window to truncate at the left edge.
bounds={1:1,2:2,3:3,4:3,5:4,**{n:sum(sq(1+24*j) for j in range(n)) for n in range(6,53)}}
threshold=[max(n for n,v in bounds.items() if v<k) for k in range(4,14)]
src=r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using U=uint64_t;
U win[57][15],ap[57][19],small[57][19][10];
int idx[1<<17],x[13]; bool good[1<<17];
U bit(int j){return U(1)<<j;}
void visit(int i,U m){
  if(i==13){
    for(int e:x)for(int d=1;3*d<=e;++d)
      for(int k=4;k<=13 && (k-1)*d<=e;++k)
        if(__builtin_popcountll(m&small[e][d][k-4])>=k-1)return;
    std::printf("%llu\n",(unsigned long long)m);return;
  }
  int j=12-i,hi=56-18*(j/4)-(j%4),lo=x[i-1]+1;
  if(i>=4)lo=std::max(lo,x[i-4]+18);
  for(int e=lo;e<=hi;++e){
    bool ok=true;
    for(int d=1;3*d<=e && ok;++d)if((m&ap[e][d])==ap[e][d])ok=false;
    for(int d=1;4*d<=e && ok;++d){
      U z=m&win[e][d];int n=__builtin_popcountll(z);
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
int main(int argc,char**argv){
  for(int i=11;i<argc;++i)good[std::atoi(argv[i])]=true;
  for(int e=0;e<=56;++e){
    for(int d=1;d<=14;++d)
      for(int j=1;j<=17 && j*d<=e;++j)win[e][d]|=bit(e-j*d);
    for(int d=1;3*d<=e;++d){
      ap[e][d]=bit(e-d)|bit(e-2*d)|bit(e-3*d);
      for(int k=4;k<=13;++k)
        for(int j=1;j<std::atoi(argv[k-3]) && j*d<=e;++j)
          small[e][d][k-4]|=bit(e-j*d);
    }
  }
  visit(1,1);
}
"""
with TemporaryDirectory() as td:
    source,exe=Path(td)/"coverage.cpp",Path(td)/"coverage"
    source.write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++17","-O3","-march=native",
                    str(source),"-o",str(exe)],check=True)
    data=subprocess.check_output([str(exe),*map(str,threshold),
                                  *(str(key(p)) for p in allowed)],timeout=180)

# Extract span-18 classes directly from endpoints; independently check
# every five-subset for all witnesses used in the disjoint-list certificate.
families={}
freq=Counter()
index={key(p):p for p in allowed}
windows=[(1<<a|1<<(a+18*d),[(a+j*d,j) for j in range(1,18)])
         for d in (1,2,3) for a in range(57-18*d)]
masks=list(map(int,data.split()))
for m in masks:
    E=set()
    for ends,mid in windows:
        if m&ends!=ends:
            continue
        v=[j for i,j in mid if m>>i&1]
        if len(v)!=3:
            continue
        p=canon((0,*v,18))
        assert p in allowed
        E.add(p)
    E=frozenset(E)
    if E not in families:
        families[E]=m
        freq.update(E)
print("Surviving translated supports:",len(masks),"distinct short-class lists:",len(families))
used=set()
packing=[]
for E in sorted(families,key=lambda e:(len(e),sum(freq[p] for p in e),sorted(e))):
    if not used.isdisjoint(E):
        continue
    used.update(E)
    S=tuple(j for j in range(57) if families[E]>>j&1)
    C=Counter(p for t in combinations(S,5) if (p:=canon(t))[-1]<=18)
    assert len(S)==13 and set(C)==E and E and E<=set(allowed)
    for t in combinations(S,4):
        assert canon(t)!=(0,1,2,3)
    for d in range(1,19):
        for r in range(d):
            v=[(j-r)//d for j in S if j%d==r]
            for i,a in enumerate(v):
                for h in range(i+3,len(v)):
                    n=1+v[h]-a
                    assert n>52 or h-i+1<=bounds[n]
    packing.append((S,sorted(C.items())))
print("Disjoint-list lower bound on additional span-18 classifications needed:",len(packing))
print("First two independently verified survivors, with every short class:",packing[:2])
```
