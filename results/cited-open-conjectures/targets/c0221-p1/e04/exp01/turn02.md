```python
from itertools import combinations
from functools import lru_cache, reduce
from math import gcd, comb
from time import monotonic
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

@lru_cache(None)
def compositions(n, d):
    if n == 1:
        return [(d,)]
    return [(i,) + a for i in range(d+1) for a in compositions(n-1,d-i)]

def stack(n,s,B,m,r):
    masks = list(combinations(range(n),s))
    cols = {(b,I):i for i,(b,I) in enumerate(
        (b,I) for b in compositions(n,B) for I in masks)}
    rows = []
    for k in range(1,B+1):
        for a in compositions(n,B-k):
            b = [a[:j]+(a[j]+k,)+a[j+1:] for j in range(n)]
            w = [r[j]+m*a[j] for j in range(n)]
            for I in masks:
                rows.append([(cols[b[j],I],1,w[j]) for j in range(n)])
            for J in combinations(range(n),s-1):
                row = []
                for j in range(n):
                    if j not in J:
                        e = (-1)**sum(i<j for i in J)
                        row.append((cols[b[j],tuple(sorted((*J,j)))],e,e*w[j]))
                rows.append(row)
    return rows,len(cols)

def independent_rows(rows,N,p=1009):
    A = np.zeros((N,len(rows)),dtype=np.int64)
    for i,row in enumerate(rows):
        for j,c,_ in row:
            A[j,i] = c%p
    piv = []
    for j in range(len(rows)):
        i = len(piv)
        nz = np.flatnonzero(A[i:,j])
        if not len(nz):
            continue
        h = i+int(nz[0])
        if h != i:
            A[[i,h]] = A[[h,i]]
        A[i,j:] = A[i,j:]*pow(int(A[i,j]),-1,p)%p
        below = i+nz[1:]
        if len(below):
            A[below,j:] = (A[below,j:] - A[below,j,None]*A[i,j:])%p
        piv.append(j)
        if len(piv)==N:
            break
    return piv

def primitive(v):
    g = reduce(gcd,v,0)
    if g>1:
        return [x//g for x in v]
    return v

def certify(n,s,B,m,r):
    rows,N = stack(n,s,B,m,r)
    selected = independent_rows(rows,N)
    R = len(selected)
    if R == N:
        return N,R,0,0
    data = {}
    for h,i in enumerate(selected):
        row = rows[i]
        data[h] = {j:ZZ(a) for j,a,c in row}
        data[h].update({N+j:ZZ(c) for j,a,c in row if c})
    M = DomainMatrix(data,(R,2*N),ZZ)
    red,D,piv = M.rref_den()
    D = int(D)
    P = list(piv)
    assert len(P)==R and max(P)<N
    pset = set(P)
    F = [j for j in range(N) if j not in pset]
    Q = [{int(j):int(x) for j,x in row.items()}
         for i in range(R) for row in [red.to_sparse().rep[i]]]
    E = [[(j-N,x) for j,x in row.items() if j>=N] for row in Q]
    H = []
    for f in F:
        v = [0]*N
        v[f] = D
        for j,row in zip(P,Q):
            v[j] = -row.get(f,0)
        v = primitive(v)
        assert all(sum(a*v[j] for j,a,c in row)==0 for row in rows)
        H.append(v)

    basis = {}
    todo = []
    def insert(y):
        while True:
            k = next((i for i,x in enumerate(y) if x),None)
            if k is None:
                return
            if k not in basis:
                y = primitive(y)
                basis[k] = y
                todo.append(y)
                return
            z = basis[k]
            g = gcd(z[k],y[k])
            u,v = z[k]//g,y[k]//g
            y = primitive([u*a-v*b for a,b in zip(y,z)])

    def step(v):
        y = [-sum(x*v[j] for j,x in row) for row in E]
        full = [0]*N
        for j,x in zip(P,y):
            full[j] = x
        for i,row in enumerate(rows):
            if sum(a*full[j]+D*c*v[j] for j,a,c in row):
                return i
        insert(y)
        return None

    for v in H:
        bad = step(v)
        if bad is not None:
            return N,R,"obstruction",bad
    h = 0
    while h<len(todo):
        v = [0]*N
        for j,x in zip(P,todo[h]):
            v[j] = x
        bad = step(v)
        if bad is not None:
            return N,R,"obstruction",bad
        h += 1
    return N,R,len(H),h

start = monotonic()
for n,top in [(4,6),(5,3)]:
    m,r = n+1,tuple(range(1,n+1))
    print("m,n,residues:",m,n,r,flush=True)
    for B in range(1,top+1):
        for s in (2,3):
            result = certify(n,s,B,m,r)
            print("B,s",B,s,"(columns, classical rank, lifted nullity, invariant correction dimension)",
                  result,"seconds",round(monotonic()-start,1),flush=True)
```
