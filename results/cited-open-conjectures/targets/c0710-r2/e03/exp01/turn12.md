```python
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def reflect(t):
    return tuple(t[-1]-x for x in reversed(t))

def canonical(t):
    d = gcd(*(x-t[0] for x in t))
    u = tuple((x-t[0])//d for x in t)
    return min(u, reflect(u))

def key(p):
    return min(sum(1 << (x-1) for x in u[1:-1]) for u in (p,reflect(p)))

# Rebuild the nonempty span-18 catalogue by factoring the difference
# between the endpoint squares. Presence is certified; completeness is not.
points = defaultdict(set)
for q in range(1,10001):
    n = 18*q
    for f in range(1,isqrt(n)+1):
        if n%f or (n//f-f)%2:
            continue
        x = (n//f-f)//2
        if gcd(x,q)!=1:
            continue
        a = x*x
        for c in combinations([i for i in range(1,18) if square(a+i*q)],3):
            t = (0,*c,18)
            if gcd(*t)!=1:
                continue
            p = canonical(t)
            if t==p:
                points[p].add((a,q))
            if reflect(t)==p:
                points[p].add((a+n,-q))

src = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using U=uint64_t;
U win[57][15],ap[57][19];
bool allowed[1<<17]; int x[13];
U bit(int j){return U(1)<<j;}
void visit(int i,U m){
  if(i==13){std::printf("%llu\n",(unsigned long long)m);return;}
  int j=12-i,hi=56-18*(j/4)-(j%4),lo=x[i-1]+1;
  if(i>=4) lo=std::max(lo,x[i-4]+18);
  for(int e=lo;e<=hi;++e){
    bool ok=true;
    for(int d=1;3*d<=e && ok;++d) if((m&ap[e][d])==ap[e][d]) ok=false;
    for(int d=1;4*d<=e && ok;++d){
      U z=m&win[e][d]; int n=__builtin_popcountll(z);
      if(n>=4) ok=false;
      if(n!=3 || 18*d>e || !(m&bit(e-18*d))) continue;
      int k=0,r=0;
      while(z){
        int h=(e-__builtin_ctzll(z))/d;
        k|=1<<(h-1); r|=1<<(17-h); z&=z-1;
      }
      if(!allowed[std::min(k,r)]) ok=false;
    }
    if(ok){x[i]=e;visit(i+1,m|bit(e));}
  }
}
int main(int argc,char**argv){
  for(int i=1;i<argc;++i)allowed[std::atoi(argv[i])]=true;
  for(int e=0;e<57;++e){
    for(int d=1;d<=14;++d)
      for(int j=1;j<=17 && j*d<=e;++j)win[e][d]|=bit(e-j*d);
    for(int d=1;3*d<=e;++d)ap[e][d]=bit(e-d)|bit(e-2*d)|bit(e-3*d);
  }
  visit(1,1);
}
"""
with TemporaryDirectory() as td:
    source,exe = Path(td)/"short.cpp",Path(td)/"short"
    source.write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++17","-O3",str(source),"-o",str(exe)],
                   check=True)
    data = subprocess.check_output([str(exe),*(str(key(p)) for p in points)],timeout=180)
supports = [tuple(i for i in range(57) if (m>>i)&1) for m in map(int,data.split())]
assert len(supports)==124

bounds = {4:3,5:4,**{n:sum(square(1+24*i) for i in range(n)) for n in range(6,53)}}
def small_windows_ok(S):
    for d in range(1,19):
        for r in range(d):
            t = [(x-r)//d for x in S if x%d==r]
            for i,a in enumerate(t):
                for j in range(i+3,len(t)):
                    n = 1+t[j]-a
                    if n<=52 and j-i+1>bounds[n]:
                        return False
    return True

families = defaultdict(list)
for S in supports:
    if small_windows_ok(S):
        E = frozenset(p for t in combinations(S,5) if (p:=canonical(t))[-1]<=18)
        assert E and E<=points.keys()
        families[E].append(S)
classes = sorted(set().union(*families))
edges = [sum(1<<classes.index(p) for p in E) for E in families]
for k in range(1,len(classes)+1):
    covers = []
    for I in combinations(range(len(classes)),k):
        mask = sum(1<<i for i in I)
        if all(mask&e for e in edges):
            covers.append(I)
    if covers:
        break
print("Restricted supports / families / classes:",
      sum(map(len,families.values())),len(families),len(classes))
print("Minimum number of complete nonempty classifications needed to cover this subproblem:",
      k,"; number of minimum covers:",len(covers))
print("One minimum classification target list:",[classes[i] for i in covers[0]])

E = min(families,key=lambda e:(len(e),sorted(e)))
S = min(families[E])
print("Two-class bottleneck support:",S,"; number with this same list:",len(families[E]))
print("Square-free-of-four-AP check:",
      not any(all(a+j*d in S for j in range(4))
              for d in range(1,19) for a in range(57-3*d)))
for p in sorted(E):
    counts = Counter()
    for a,q in points[p]:
        for d in range(1,56//18+1):
            for b in range(57-18*d):
                A,Q = d*d*a-b*d*q,d*q
                counts[sum(square(A+j*Q) for j in range(57))] += 1
    print("Class, bounded point list, placement histogram:",p,sorted(points[p]),sorted(counts.items()))
    for t in combinations(S,5):
        if canonical(t)!=p:
            continue
        d = gcd(*(x-t[0] for x in t))
        b = t[0]
        if tuple((x-b)//d for x in t)!=p:
            b,d=t[-1],-d
        for a,q in points[p]:
            A,Q=d*d*a-b*d*q,d*q
            assert all(square(A+j*Q) for j in t)
            j=next(j for j in S if not square(A+j*Q))
            v=A+j*Q
            print("  Actual offsets, map (b,d), integer (A,Q), failing offset/value/floor-root:",
                  t,(b,d),(A,Q),(j,v,isqrt(v) if v>=0 else None))
```
