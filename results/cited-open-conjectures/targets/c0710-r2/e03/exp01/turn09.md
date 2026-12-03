```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

@lru_cache(None)
def norm(t):
    g = gcd(*t)
    u = tuple(x//g for x in t)
    return min(u, tuple(u[-1]-x for x in reversed(u)))

def cls(t):
    return norm(tuple(x-t[0] for x in t))

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

points = defaultdict(set)
for q in range(1,10001):
    n = 18*q
    for f in range(1,isqrt(n)+1):
        if n%f or (n//f-f)%2:
            continue
        x = (n//f-f)//2
        if gcd(x,q) != 1:
            continue
        a = x*x
        mid = [j for j in range(1,18) if sq(a+j*q)]
        for c in combinations(mid,3):
            t = (0,*c,18)
            if gcd(*t) != 1:
                continue
            p = cls(t)
            if t == p:
                points[p].add((a,q))
            if tuple(18-j for j in reversed(t)) == p:
                points[p].add((a+n,-q))

def key(p):
    return min(sum(1<<(j-1) for j in p[1:-1]),
               sum(1<<(17-j) for j in p[1:-1]))

# Output only supports for which EVERY short five-class has an
# explicit nonconstant point. No completeness assumption is made.
src = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using U=uint64_t;
U win[57][15],ap[57][19];
int x[13]; bool good[1<<17];
U bit(int j){return U(1)<<j;}
void visit(int i,U m){
  if(i==13){std::printf("%llu\n",(unsigned long long)m);return;}
  int j=12-i,hi=56-18*(j/4)-(j%4),lo=x[i-1]+1;
  if(i>=4) lo=std::max(lo,x[i-4]+18);
  for(int e=lo;e<=hi;++e){
    bool ok=true;
    for(int d=1;3*d<=e && ok;++d) if((m&ap[e][d])==ap[e][d]) ok=false;
    for(int d=1;4*d<=e && ok;++d){
      U z=m&win[e][d];
      int n=__builtin_popcountll(z);
      if(n>=4) ok=false;
      if(n!=3 || 18*d>e || !(m&bit(e-18*d))) continue;
      int k=0,r=0;
      while(z){
        int h=(e-__builtin_ctzll(z))/d;
        k|=1<<(h-1);r|=1<<(17-h);z&=z-1;
      }
      if(!good[std::min(k,r)]) ok=false;
    }
    if(ok){x[i]=e;visit(i+1,m|bit(e));}
  }
}
int main(int argc,char**argv){
  for(int i=1;i<argc;++i)good[std::atoi(argv[i])]=true;
  for(int e=0;e<57;++e){
    for(int d=1;d<=14;++d)
      for(int j=1;j<=17 && j*d<=e;++j)win[e][d]|=bit(e-j*d);
    for(int d=1;3*d<=e;++d)ap[e][d]=bit(e-d)|bit(e-2*d)|bit(e-3*d);
  }
  visit(1,1);
}
"""
with TemporaryDirectory() as td:
    p, exe = Path(td)/"test.cpp", Path(td)/"test"
    p.write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++17","-O3","-march=native",
                    str(p),"-o",str(exe)],check=True)
    data = subprocess.check_output([str(exe),*(str(key(t)) for t in points)],
                                   timeout=190).splitlines()
supports = [tuple(j for j in range(57) if (int(line)>>j)&1) for line in data]
assert len(supports)==124

# Impose the already-settled small-window bounds on every affine
# subwindow, not just on the whole support. At N=4,5 the bounds are 3,4.
bounds = {4:3, 5:4, **{n:sum(sq(1+24*i) for i in range(n)) for n in range(6,53)}}
def small_windows_ok(S):
    for d in range(1,15):
        for r in range(d):
            t = [(x-r)//d for x in S if x%d==r]
            for i,a in enumerate(t):
                for j in range(i+3,len(t)):
                    n = 1+t[j]-a
                    if n<=52 and j-i+1>bounds[n]:
                        return False
    return True

families = {}
for S in supports:
    if small_windows_ok(S):
        E = frozenset(p for t in combinations(S,5) if (p:=cls(t))[-1]<=18)
        assert E and E <= points.keys()
        families.setdefault(E,S)
print("Supports surviving all small-window bounds:",sum(map(small_windows_ok,supports)),
      "distinct short-class lists:",len(families))
print("Family sizes:",sorted(Counter(map(len,families)).items()))
if families:
    # Exact maximum number of pairwise-disjoint short-class lists;
    # every such list needs its own nonempty classification.
    classes = sorted(set.union(set(),*map(set,families)))
    masks = [(sum(1<<classes.index(p) for p in E),E) for E in families]
    packing = {0:()}
    for m,E in masks:
        for used,L in list(packing.items()):
            if used&m==0 and len(L)+1>len(packing.get(used|m,())):
                packing[used|m]=(*L,E)
    best = max(packing.values(),key=len)
    print("Maximum disjoint packing of nonempty-class requirements:",len(best))
    for E in best:
        S = families[E]
        print("Support:",S)
        for p in sorted(E):
            a,q = min(points[p])
            roots = tuple(isqrt(a+q*j) for j in p)
            assert all(x*x==a+q*j for x,j in zip(roots,p))
            print("  class, primitive start/step, roots:",p,(a,q),roots)
print("Local exact elliptic tools:",{b:shutil.which(b) for b in ("gp","sage","mwrank")})
```
