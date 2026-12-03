```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial
import sympy as sp

# For either paired-label K, project the double-coset rows onto position
# matchings. X[M] counts selected even right K-cosets inducing M.
n = 16
edges = tuple(combinations(range(n), 2))
P = tuple((2*i, 2*i+1) for i in range(5))
fixed = dict(P) | {b:a for a,b in P}

def mate(es):
    d = dict(es)
    d.update({b:a for a,b in es})
    return tuple(d[i] for i in range(n))

def key(m):
    # Alternating paths between the six unmatched points, and cycles.
    seen = set()
    paths, cycles = [], []
    for i in range(10,16):
        if i in seen:
            continue
        j, k = i, 0
        while True:
            seen.add(j)
            j = m[j]
            seen.add(j)
            if j not in fixed:
                break
            j = fixed[j]
            k += 1
        paths.append(k)
    for i in range(10):
        if i in seen:
            continue
        j, k = i, 0
        while j not in seen:
            seen.update((j, m[j]))
            j = fixed[m[j]]
            k += 1
        cycles.append(k)
    return tuple(sorted(paths)), tuple(sorted(cycles))

def swap(m,a,b):
    if m[a] == b:
        return m
    s = list(m)
    c,d = m[a],m[b]
    s[a],s[b],s[c],s[d] = d,c,b,a
    return tuple(s)

m0 = mate(P+((10,11),(12,13),(14,15)))
reps = [m0]
idx = {key(m0):0}
rows = []
for m in reps:
    row = Counter()
    for a,b in edges:
        z = swap(m,a,b)
        k = key(z)
        if k not in idx:
            idx[k] = len(reps)
            reps.append(z)
        row[idx[k]] += 1
    assert sum(row.values()) == 120
    rows.append(row)
Q = sp.Matrix([[r[j] for j in range(len(rows))] for r in rows])
assert all(v % 2 == 0 for v in Q)
B = Q/2
detmod = int(B.det(method='domain-ge')) % 101
assert detmod != 0
fiber_odd = 2**7 * factorial(8)
Ksize = factorial(8)
rhs = fiber_odd // Ksize
orbitmean = sp.Rational(rhs,120)
assert Q*sp.ones(Q.rows,1)*orbitmean == rhs*sp.ones(Q.rows,1)
print("paired systems: |K|, odd permutations per matching, projected RHS:",
      Ksize,fiber_odd,rhs)
print("five-edge stabilizer quotient dimension, det(Q/2) mod 101, forced average X:",
      Q.rows,detmod,orbitmean)

# Relabel a Singer cycle as (0,...,14)(15). Its cube has three 5-cycles.
g = tuple((i+3)%15 if i<15 else 15 for i in range(16))
Ps = tuple((i,i+1) for i in range(0,15,3))
unused = sorted(set(range(16))-set(sum(Ps,())))
def matchings(v):
    if not v:
        yield ()
    else:
        for i in range(1,len(v)):
            for rest in matchings(v[1:i]+v[i+1:]):
                yield ((v[0],v[i]),)+rest
F = {mate(Ps+q) for q in matchings(unused)}
def act(m):
    u = [0]*16
    for i in range(16):
        u[g[i]]=g[m[i]]
    return tuple(u)
sizes = []
todo = set(F)
while todo:
    m = next(iter(todo))
    orb = {m}
    z = act(m)
    while z != m:
        orb.add(z)
        z = act(z)
    assert orb <= todo
    todo -= orb
    sizes.append(len(orb))
print("Singer-stable partial matching:", Ps, "completion orbit sizes:", sizes,
      "forced sum X:",len(F)*orbitmean)
assert all(s==5 for s in sizes) and (len(F)*orbitmean)%5 != 0

# Start the AGL/C13 screen: compute precisely which zero eigenvalue
# representations can survive on the affine side of the row system.
def parts(n,hi=None):
    if n==0:
        yield ()
        return
    for i in range(min(n,n if hi is None else hi),0,-1):
        for p in parts(n-i,i):
            yield (i,)+p
def ctype(perm):
    seen=0
    lengths=[]
    for i in range(len(perm)):
        if seen>>i&1:
            continue
        j,k=i,0
        while not (seen>>j&1):
            seen |= 1<<j
            j=perm[j]
            k+=1
        lengths.append(k)
    return tuple(sorted(lengths,reverse=True))
L=Counter()
for a in range(1,16):
    for b in range(1,16):
        if b==a: continue
        span=(0,a,b,a^b)
        for c in range(1,16):
            if c in span: continue
            half=span+tuple(i^c for i in span)
            for d in range(1,16):
                if d in half: continue
                lin=half+tuple(i^d for i in half)
                for t in range(16):
                    L[ctype(tuple(i^t for i in lin))]+=1
@lru_cache(None)
def char(beta,cy):
    if not cy: return 1
    h=cy[0]
    ans=0
    for i,b in enumerate(beta):
        v=b-h
        if v<0 or v in beta: continue
        sg=(-1)**sum(v<x<b for x in beta)
        new=tuple(sorted(beta[:i]+beta[i+1:]+(v,),reverse=True))
        ans+=sg*char(new,cy[1:])
    return ans
def chi(lam,cy):
    return char(tuple(x+len(lam)-1-i for i,x in enumerate(lam)),cy)
zero=[p for p in parts(16) if sum(x*(x-1-2*i) for i,x in enumerate(p))==0]
order=sum(L.values())
assert order==322560
print("AGL/C13 double cosets/parity and required selections:",
      factorial(16)//(2*order*13),factorial(14)//(order*13))
for p in zero:
    u=sum(v*chi(p,cy) for cy,v in L.items())
    v=chi(p,(1,)*16)+12*chi(p,(13,1,1,1))
    assert u%order==v%13==0
    print("zero shape, affine multiplicity, C13 multiplicity:",p,u//order,v//13)
```
