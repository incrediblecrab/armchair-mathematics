```python
from itertools import combinations
from math import gcd, isqrt
from collections import defaultdict, Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def canon(t):
    g = gcd(*(i-t[0] for i in t))
    u = tuple((i-t[0])//g for i in t)
    return min(u, tuple(u[-1]-j for j in reversed(u)))

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

# Keep only span-18 classes with an explicit nonconstant solution.
# With square endpoints, q divides the endpoint difference divided by
# 18; factoring 18*q finds every possible pair for this bounded search.
points = defaultdict(set)
for q in range(1, 10001):
    n = 18*q
    for f in range(1, isqrt(n)+1):
        if n%f or (n//f-f)%2:
            continue
        x = (n//f-f)//2
        if gcd(x,q) != 1:
            continue
        a = x*x
        mid = [j for j in range(1,18) if sq(a+j*q)]
        for c in combinations(mid,3):
            if gcd(18,*c) != 1:
                continue
            t = (0,*c,18)
            p = canon(t)
            if t == p:
                points[p].add((a,q))
            if tuple(18-j for j in reversed(t)) == p:
                points[p].add((a+n,-q))

def key(p):
    k = sum(1<<(j-1) for j in p[1:-1])
    r = sum(1<<(17-j) for j in p[1:-1])
    return min(k,r)

print("Span-18 classes with a primitive point through step 10000:",
      len(points), flush=True)

src = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using U=uint64_t;
U win[57][15], ap[57][19], sample[12];
int x[13], cnt[12], maxknown[12], verified[1<<17], seen[1<<17], serial;
U bit(int i){return U(1)<<i;}
void visit(int i,U m){
  if(i==13){
    ++serial;
    int known=0,unknown=0;
    for(int e:x) for(int d=1;18*d<=e;++d){
      if(!(m&bit(e-18*d))) continue;
      U z=m&win[e][d];
      if(__builtin_popcountll(z)!=3) continue;
      int k=0,r=0;
      while(z){
        int h=(e-__builtin_ctzll(z))/d;
        k|=1<<(h-1);r|=1<<(17-h);
        z&=z-1;
      }
      k=std::min(k,r);
      if(seen[k]==serial) continue;
      seen[k]=serial;
      if(verified[k]) ++known; else ++unknown;
    }
    ++cnt[unknown];
    if(!sample[unknown] || known>maxknown[unknown]){
      sample[unknown]=m;maxknown[unknown]=known;
    }
    return;
  }
  int j=12-i,hi=56-18*(j/4)-(j%4),lo=x[i-1]+1;
  if(i>=4) lo=std::max(lo,x[i-4]+18);
  for(int e=lo;e<=hi;++e){
    bool ok=true;
    for(int d=1;3*d<=e && ok;++d) if((m&ap[e][d])==ap[e][d]) ok=false;
    for(int d=1;4*d<=e && ok;++d) if(__builtin_popcountll(m&win[e][d])>=4) ok=false;
    if(ok){x[i]=e;visit(i+1,m|bit(e));}
  }
}
int main(int argc,char**argv){
  for(int i=1;i<argc;++i) verified[std::atoi(argv[i])]=1;
  for(int e=0;e<57;++e){
    for(int d=1;d<=14;++d)
      for(int j=1;j<=17 && j*d<=e;++j) win[e][d]|=bit(e-j*d);
    for(int d=1;3*d<=e;++d) ap[e][d]=bit(e-d)|bit(e-2*d)|bit(e-3*d);
  }
  visit(1,1);
  for(int n=0;n<12;++n) if(cnt[n])
    std::printf("%d %d %d %llu\n",n,cnt[n],maxknown[n],(unsigned long long)sample[n]);
}
"""
with TemporaryDirectory() as td:
    p, exe = Path(td)/"test.cpp", Path(td)/"test"
    p.write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++17","-O3","-march=native",
                    str(p),"-o",str(exe)],check=True)
    data = subprocess.check_output([str(exe),*(str(key(t)) for t in points)],
                                   timeout=190).splitlines()
rows = [tuple(map(int,l.split())) for l in data]
assert sum(row[1] for row in rows) == 121751
print("Histogram (# short classes without a point in the bounded list, # supports):",
      [(u,n) for u,n,k,m in rows])
u,n,k,m = rows[0]
S = tuple(j for j in range(57) if m&(1<<j))
C = Counter(p for t in combinations(S,5) if (p:=canon(t))[-1]<=18)
assert len(S)==13 and all(p[-1]==18 for p in C)
assert len(C.keys()-points.keys())==u and len(C.keys()&points.keys())==k
print("Support attaining minimum unresolved classes:",S)
for p in sorted(C):
    print(p,"multiplicity",C[p],"explicit primitive points",sorted(points.get(p,())))
```
