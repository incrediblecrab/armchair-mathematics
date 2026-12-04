```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
import tempfile, os, pickle

# Enumerate cubic gates by matching the four cubic coefficients of their
# four-input halves. Both halves must have zero quartic coefficient.
def paritymask(s):
    return sum(1 << x for x in range(16) if (x & s).bit_count() % 2)
masks4 = [paritymask(15 ^ (1 << i)) for i in range(4)]
bins = defaultdict(list)
for t in range(65536):
    c = t.bit_count()
    if 2*(t & paritymask(15)).bit_count() == c:
        bins[tuple(c-2*(t&m).bit_count() for m in masks4)].append(t)
pool = {a | (b << 16) for ts in bins.values() for a in ts for b in ts}
print("labelled", len(pool))
swaps = [(1 << i, sum(1 << x for x in range(32) if (x >> i) & 3 == 1))
         for i in range(4)]
reps = []
while pool:
    t = pool.pop()
    reps.append(t)
    todo = [t]
    while todo:
        a = todo.pop()
        for d,m in swaps:
            v = (a ^ (a >> d)) & m
            b = a ^ v ^ (v << d)
            if b in pool:
                pool.remove(b)
                todo.append(b)
print("S5 orbits", len(reps))

def profile(t):
    c = [(t >> s) & 1 for s in range(32)]
    for i in range(5):
        for s in range(32):
            if s & (1 << i):
                c[s] -= c[s ^ (1 << i)]
    assert not any(c[s] for s in range(32) if s.bit_count() > 3)
    supp = [s for s in range(1,32) if c[s]]
    H = tuple(s for s in supp if not any(s != u and s & u == s for u in supp))
    a = [0,-1,0,0]
    g = [[0]*3 for _ in range(5)]
    for s,w in enumerate(c):
        if not w: continue
        j = s.bit_count()
        a[j] += w
        for i in range(5):
            if s & (1 << i): g[i][j-1] += w
    # Remove roots 0 and 1; they are outside the search.
    while any(a) and not a[0]: a=a[1:]
    while any(a) and not sum(a):
        b=a[:-1]
        for j in range(1,len(b)): b[j] += b[j-1]
        a=b
    a=tuple((a+[0]*4)[:4])
    return H,a,tuple(map(tuple,g))

@lru_cache(None)
def templates(H):
    # For every subset of maximal supports, use the uniformly averaged
    # quadratic constraint. Clear denominators in its Cauchy bound.
    seen=set()
    for r in range(1,len(H)+1):
        for hs in combinations(H,r):
            m=[sum((s>>i)&1 for s in hs) for i in range(5)]
            den=1
            for z in m:
                if z: den=den*z//gcd(z,den)
            seen.add((sum(1<<i for i in range(5) if m[i]),
                      tuple(r*den//z if z else 0 for z in m),den))
    return sorted(seen,key=lambda x:(-x[0].bit_count(),x[2]))

def cert(v,D,H):
    if sum(map(abs,v)) <= D: return True
    vv=[x*x for x in v]
    if sum(vv)>D*D: return False
    active=sum(1<<i for i in range(5) if v[i])
    return any(active & ~s == 0 and sum(x*y for x,y in zip(w,vv)) <= d*D*D
               for s,w,d in templates(H))

def visit(H,a,g,k,n,depth):
    A,B,C,E=a
    def F(j): return ((E*j+C*n)*j+B*n*n)*j+A*n**3
    def dF(j): return (3*E*j+2*C*n)*j+B*n*n
    l,r=3*F(k),3*F(k+1)
    ff=(l,l+dF(k),r-dF(k+1),r)
    if min(ff)>0 or max(ff)<0: return True
    v=tuple(2*((c*k+b*n)*k+u*n*n) for u,b,c in g)
    w=tuple(z+b*n+2*c*k for z,(u,b,c) in zip(v,g))
    y=tuple(z+2*(b*n+(2*k+1)*c) for z,(u,b,c) in zip(v,g))
    if all(cert(z,2*n*n,H) for z in (v,w,y)): return True
    if not depth: return False
    return (visit(H,a,g,2*k,2*n,depth-1) and
            visit(H,a,g,2*k+1,2*n,depth-1))

stats=Counter()
pending=[]
for t in reps:
    H,a,g=profile(t)
    kind="identity" if not any(a) else "isolated"
    active=sum(1<<i for i in range(5) if any(g[i]))
    if not active or any(active & ~s == 0 for s in H):
        # At a fixed bias, Bessel for standardized inputs/output gives
        # sum(partial_i h)^2 <= 1, including at a nonfair fixed point.
        result="Bessel"
    elif visit(H,a,g,0,1,7):
        result="Bernstein-certified"
    else:
        result="pending"
        pending.append((t,H,a,g))
    stats[kind,result]+=1
print("exact first pass",sorted(stats.items()))
print("pending examples",[(hex(t),H,a,g) for t,H,a,g in pending[:5]])
path=os.path.join(tempfile.mkdtemp(prefix="five-cubic-delay-"),"profiles.pkl")
with open(path,"wb") as f: pickle.dump((reps,pending),f)
print("scratch",path)
```
