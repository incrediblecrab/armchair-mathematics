```python
from pathlib import Path
import tempfile, sys, shutil, ctypes.util, importlib.util
from collections import Counter
from itertools import accumulate
from math import comb

work = Path(tempfile.mkdtemp(prefix="mac16-"))
print("WORK", work, flush=True)
src = r'''
from functools import cache
from itertools import product, accumulate
from collections import Counter
from math import comb

@cache
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((a,)+p for a in range(min(cap,n),0,-1)
                 for p in parts(n-a,a))

@cache
def pref(p):
    return tuple(accumulate(p+(0,)*(16-len(p))))

def dom(p,r):
    return all(a>=b for a,b in zip(pref(p),pref(r)))

def strict(p,r):
    return len(p)<len(r) and all(a>b for a,b in
                                zip(pref(p)[:len(r)-1],pref(r)))

def conj(p):
    return tuple(sum(i>=j for i in p) for j in range(1,1+max(p,default=0)))

def hooks(p):
    c=conj(p)
    return Counter((w-j,c[j-1]-i) for i,w in enumerate(p)
                   for j in range(1,w+1))

def star(p,w,N):
    return tuple(w-v for v in reversed(p+(0,)*(N-len(p))) if v<w)

def complement_reduces(p,r):
    w,N=p[0],len(r)
    if w*N>=32:
        return False
    s=star(p,w,N)
    # h_k(p)/h_k(s) must be positive in this direction.
    return not (hooks(s)-hooks(p))

@cache
def strips(p,h):
    if not p:
        return ()
    out=[]
    for x in product(*(range(v,w+1) for w,v in zip(p,p[1:]+(0,)))):
        if sum(x)==sum(p)-h:
            out.append(tuple(a for a in x if a))
    return tuple(out)

@cache
def edges(p,r):
    if not r:
        return ()
    return tuple(v for v in strips(p,r[0]) if dom(v,r[1:]))

def adeg(p):
    return sum(comb(a,2) for a in p)

def nstat(p):
    return sum(i*a for i,a in enumerate(p))

P=parts(16)
S=tuple((p,r) for p in P for r in P if strict(p,r))
'''
(work/"core.py").write_text(src)
sys.path.insert(0,str(work))
from core import *

print("partitions, dominated, strict pairs:",len(P),
      sum(dom(p,r) for p in P for r in P),len(S))
print("strict by m:",sorted(Counter(16-len(r) for p,r in S).items()))
red={(p,r) for p,r in S if complement_reduces(p,r)}
column={(p,r) for p,r in S if len(r)==16}
print("smaller complements with hook containment, columns, overlap, other:",
      len(red),len(column),len(red&column),len(S)-len(red|column))

# Exact m=0 certificate: (5.2) and the top u coefficient in (2.6)'s
# principal specialization give A_{lambda,1^16}=(t;t)_16 q^{n(lambda')}.
f=[1]
for j in range(1,17):
    g=[0]*(len(f)+j-1)
    for i,c in enumerate(f):
        for h in range(j):
            g[i+h]+=c
    f=g
assert len(f)==121 and min(f)==1 and f==f[::-1]
print("column R=q^a F(t): distinct a, [t^60]F, sum(F):",
      len({adeg(p) for p,r in column}),f[60],sum(f))

# Size the exact branching computation; no filesystem scan.
seen=set()
def visit(p,r):
    if (p,r) in seen: return
    seen.add((p,r))
    if r:
        for v in edges(p,r): visit(v,r[1:])
for p in P:
    for r in P:
        if dom(p,r): visit(p,r)
print("branch states, edges, distinct strip weights:",len(seen),
      sum(len(edges(p,r)) for p,r in seen),
      len({(p,v) for p,r in seen for v in edges(p,r)}))
print("available backends:",
      {x:bool(importlib.util.find_spec(x)) for x in ("flint","gmpy2","numba")},
      {x:bool(shutil.which(x)) for x in ("c++","g++")},
      {x:bool(ctypes.util.find_library(x)) for x in ("gmp","gmpxx","flint")})
```
