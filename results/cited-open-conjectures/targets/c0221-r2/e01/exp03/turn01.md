```python
from itertools import permutations, product
from functools import cache
from collections import Counter, deque
from math import gcd
import sympy as sp

shapes = [((4,), 1), ((3, 1), 3), ((2, 2), 2), ((2, 1, 1), 3), ((1, 1, 1, 1), 1)]
perms = list(permutations(range(4)))

@cache
def young(shape):
    rows, start = [], 0
    for k in shape:
        rows.append(tuple(range(start, start+k)))
        start += k
    cols = [tuple(row[i] for row in rows if len(row) > i) for i in range(shape[0])]
    def group(parts):
        return [p for p in perms if all({p[i] for i in b} == set(b) for b in parts)]
    return [(tuple(c[r[i]] for i in range(4)),
             (-1)**sum(c[i] > c[j] for i in range(4) for j in range(i+1, 4)))
            for r in group(rows) for c in group(cols)]

@cache
def comps(a, k):
    if k == 1:
        return [(a,)]
    return [(i,)+t for i in range(a+1) for t in comps(a-i, k-1)]

@cache
def mons(a, b):
    return [tuple(zip(x,y)) for x,y in product(comps(a,4), comps(b,4))
            if all((i+j)%2 == 0 for i,j in zip(x,y))]

def primitive(v):
    v = {i:x for i,x in v.items() if x}
    if not v:
        return v
    g = gcd(*v.values())
    if v[min(v)] < 0:
        g = -g
    return {i:x//g for i,x in v.items()}

def insert(ech, vec):
    v = primitive(vec)
    while v:
        i = min(v)
        if i not in ech:
            ech[i] = v
            return True
        t, a, b = ech[i], ech[i][i], v[i]
        g = gcd(a,b)
        a, b = a//g, b//g
        v = primitive({k:a*v.get(k,0)-b*t.get(k,0) for k in v.keys() | t.keys()})
    return False

@cache
def projected(a,b,shape):
    ech, basis, images = {}, [], {}
    for m in mons(a,b):
        v = Counter()
        for p,s in young(shape):
            v[tuple(m[i] for i in p)] += s
        images[m] = {i:x for i,x in v.items() if x}
        if insert(ech,images[m]):
            basis.append(m)
    coords = {m:i for i,m in enumerate(sorted(ech))}
    images = {m:{coords[t]:x for t,x in v.items() if t in coords}
              for m,v in images.items()}
    return basis, images

def matrices(a,b,shape):
    target, proj = projected(a,b,shape)
    A,B = [],[]
    for i,j in product(range(a+1),range(b+1)):
        if not i+j or (i+j)%2:
            continue
        for m in projected(a-i,b-j,shape)[0]:
            h,k = Counter(),Counter()
            for s,(x,y) in enumerate(m):
                n = m[:s]+((x+i,y+j),)+m[s+1:]
                for t,z in proj[n].items():
                    h[t] += z
                    k[t] += (x+y)*z
            A.append({t:z for t,z in h.items() if z})
            B.append({t:z for t,z in k.items() if z})
    return len(target), A, B

def test(a,b,shape):
    n,A,B = matrices(a,b,shape)
    piv, C = {}, []
    for i,col in enumerate(A):
        if insert(piv,col):
            C.append(i)
    R = sorted(piv)
    F = sorted(set(range(n))-set(R))
    r = len(R)
    if not F:
        return n,len(A),r,0,None
    if r:
        M = sp.Matrix([[A[j].get(i,0) for j in C] for i in R])
        adj, den = M.to_DM().inv_den()
        adj = [[int(v) for v in row] for row in adj.to_Matrix().tolist()]
        den = int(den)
    else:
        adj, den = [],1
    def negsolve(z):
        return [-sum(x*y for x,y in zip(z,col)) for col in zip(*adj)]
    def dot(u,v):
        return sum(u.get(i,0)*x for i,x in v.items())
    # Initial rows span the full classical left kernel. Extend each row by
    # cancelling its next coefficient on pivot columns, with free entries zero.
    seen, todo = {}, deque()
    def enqueue(u,k):
        u = primitive(u)
        if insert(seen,u):
            todo.append((u,k))
    for f in F:
        u = dict(zip(R,negsolve([A[j].get(f,0) for j in C])))
        u[f] = den
        assert all(dot(u,col)==0 for col in A)
        enqueue(u,0)
    while todo:
        u,k = todo.popleft()
        v = [dot(u,col) for col in B]
        w = {i:x for i,x in zip(R,negsolve([v[j] for j in C])) if x}
        for j,col in enumerate(A):
            if den*v[j]+dot(w,col):
                return n,len(A),r,len(seen),(k+1,j)
        enqueue(w,k+1)
    return n,len(A),r,len(seen),None

for a,b in [(5,3),(4,4),(6,4),(5,5)]:
    totals = [0,0,0]
    for shape,f in shapes:
        n,h,r,k,failure = test(a,b,shape)
        print((a,b),shape,"target/source/rank0/closure-dim/obstruction",
              n,h,r,k,failure,flush=True)
        for i,v in enumerate((n,h,r)):
            totals[i] += f*v
    assert totals[0] == len(mons(a,b))
    assert totals[1] == sum(len(mons(a-i,b-j)) for i in range(a+1) for j in range(b+1)
                            if i+j>0 and (i+j)%2==0)
    print("TOTAL",(a,b),totals,"classical harmonic dim",totals[0]-totals[2],flush=True)
```
