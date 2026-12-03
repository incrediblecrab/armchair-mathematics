```python
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, gcd
from collections import Counter
from functools import lru_cache
from importlib.util import find_spec
from shutil import which
from ctypes.util import find_library
from sympy import factorint

T = (0,1,49,51,65)
P = (1,19,29,33,46,53)
common = (0,1,4,19,29,33,38,46,52,53,55)
masks = [tuple(sorted((*common,i,j))) for i in (8,12) for j in (30,39)]
print("local arithmetic backends:", {k:which(k) for k in ("gp","mwrank","sage","Magma")},
      "libpari:",find_library("pari"),
      "python:",{k:find_spec(k) is not None for k in ("cypari2","flint","sage")})

def sqrtq(q):
    if q <= 0:
        return None
    a,b = q.as_integer_ratio()
    x,y = isqrt(a),isqrt(b)
    return F(x,y) if x*x==a and y*y==b else None

@lru_cache(None)
def primef(n):
    return tuple(int(p) for p in factorint(abs(n)))

def sf(n):
    return (-1 if n<0 else 1)*int(__import__("math").prod(
        int(p) for p,e in factorint(abs(n)).items() if e%2))

def plus_classes(m,n,c):
    out = [1]
    for p in primef(2*m*n*abs(c)):
        out += [x*p for x in out]
    return out

def anchors(S):
    out = []
    for A,B in combinations(S,2):
        sp = []
        for i in S:
            if i in (A,B):
                continue
            k = sqrtq(F(i-B,i-A))
            if k is not None:
                m,n = k.as_integer_ratio()
                c = sf((B-A)*(i-A))
                sp.append((i,m,n,c))
        if len(sp)>=2:
            out.append((A,B,sp))
    return out

for name,S in [("induced quintet",T),("six paired hits",P),("eleven shared hits",common),
               *[(f"mask {j}",s) for j,s in enumerate(masks)]]:
    H = anchors(S)
    print(name,"split-factor anchor histogram",dict(Counter(len(s) for a,b,s in H)),
          "examples",[(a,b,[i for i,*_ in s]) for a,b,s in H][:16])

# Exact local square-class sieve, now on the pullback itself.  The
# squarefree classes attach to primitive linear forms, not to values
# after dehomogenizing with an unchecked denominator.  Include every
# hit's quadratic condition, including nonsplit quadratics.
def pair_twists(S,A,B,left,right):
    d = B-A
    i,m,n,c = left
    j,M,N,C = right
    es = plus_classes(m,n,c)
    fs = plus_classes(M,N,C)
    rows = [(e,sf(e*c),f,sf(f*C)) for e in es for f in fs]
    for p,k in [(2,8),(3,4),(5,3),(7,3),(11,2),(13,2),(17,1),(19,1),(23,1),(31,1)]:
        mod = p**k
        squares = {x*x%mod for x in range(mod)}
        classes = set(v for row in rows for v in row)
        vals = {g:{g*x%mod for x in squares} for g in classes}
        flags = [[0]*mod for _ in range(4)]
        for col in range(4):
            groups = {}
            for h,row in enumerate(rows):
                v = row[col]
                groups[v] = groups.get(v,0) | 1<<h
            for v,bits in groups.items():
                for x in vals[v]:
                    flags[col][x] |= bits
        units = (1,3,5,7) if p==2 else (1,next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1))
        good = 0
        allrows = (1<<len(rows))-1
        for invert,choices in ((False,range(mod)),(True,range(0,mod,p))):
            for v in choices:
                x,y = (1,v) if invert else (v,1)
                if any(d*((h-A)*x*x+(B-h)*y*y)%mod not in squares for h in S):
                    continue
                z = (n*x+m*y,n*x-m*y,N*x+M*y,N*x-M*y)
                for u in units:
                    f0 = allrows
                    for a,b in enumerate(z):
                        f0 &= flags[a][u*b%mod]
                    good |= f0
        rows = [r for h,r in enumerate(rows) if good>>h&1]
    trivial = (sf(n+m),sf(n-m),sf(N+M),sf(N-M))
    assert trivial in rows
    return rows

# For three extra indices i,j,k, a surviving twist gives a quartic
# e_i*e_j*(B-A)*(n_i*s ± m_i)*(n_j*s ± m_j)*
# ((k-A)*s²+B-k) = square.  Its rank-zero cases would give a complete
# finite list for s, not a bounded parameter search.
for label,S in (("T",T),("P",P),("shared",common)):
    rows_count = Counter()
    best = []
    for A,B,sp in anchors(S):
        for left,right in combinations(sp,2):
            rows = pair_twists(S,A,B,left,right)
            rows_count[len(rows)] += 1
            best.append((len(rows),A,B,left,right,rows[:4]))
    print(label,"number of split pairs by locally surviving twist count:",dict(rows_count))
    for line in sorted(best)[:8]:
        print(label,"priority",line)
```
