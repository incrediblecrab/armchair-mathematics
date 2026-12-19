```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict
from math import gcd, prod
import tempfile
import numpy as np
from sympy import Matrix

P = 65537
triples = list(combinations(range(6), 3))
tabs = [(a,b,s) for a in triples for b in triples if all(i <= j for i,j in zip(a,b))
        for s in range(b[0],6)]
assert len(tabs) == 840

# Exponents use two bits per row, six bits per column; column 7 has index 6.
def var(i,j):
    return 1 << (6*j+2*i)

@lru_cache(None)
def minor(a, translated):
    terms = []
    cols = [(a,1)]
    if translated:
        cols += [(a[:i]+(6,)+a[i+1:],-1) for i in range(3)]
    for b,t in cols:
        for p in permutations(range(3)):
            inv = sum(p[i]>p[j] for i,j in combinations(range(3),2))
            terms.append((sum(var(i,b[p[i]]) for i in range(3)), t*(-1)**inv))
    return terms

@lru_cache(None)
def orbit(u):
    v, swaps, ties = u, 0, 0
    for i in range(3):
        h = 12*i
        a,b = (u>>h)&63, (u>>(h+6))&63
        if a == b:
            ties |= 1<<i
        elif a > b:
            swaps |= 1<<i
            v ^= ((a^b)<<h) | ((a^b)<<(h+6))
    return v,swaps,ties

def add(D,u,t,mask):
    v,swaps,ties = orbit(u)
    if not ties & mask:
        D[v] += -t if (swaps&mask).bit_count()%2 else t

def tableau(tab,mask,translated):
    a,b,s = tab
    D = defaultdict(int)
    for u,h in minor(a,translated):
        for v,k in minor(b,translated):
            w = u+v
            add(D,w+var(0,s),h*k,mask)
            if translated:
                add(D,w+var(0,6),-h*k,mask)
    return {u:t for u,t in D.items() if t}

def source(mask):
    ech, selected = {}, []
    for i,tab in enumerate(tabs):
        D = {u:t%P for u,t in tableau(tab,mask,False).items() if t%P}
        while D:
            u = min(D)
            c = D[u]
            if u not in ech:
                inv = pow(c,-1,P)
                ech[u] = {v:t*inv%P for v,t in D.items()}
                selected.append(i)
                break
            for v,t in ech[u].items():
                a = (D.get(v,0)-c*t)%P
                if a:
                    D[v] = a
                else:
                    D.pop(v,None)
    return selected

# T^{-1} D_{q,d} T times (1+q)(1+2q), with T the source/target
# column-total rescaling. For order 2 the multiplier on an ordinary
# derivative is 1+2q or 1+q for source column total 2 or 3; for order 3 it is 1.
lower = [[] for _ in range(64)]
for z in range(64):
    e = tuple((z>>(2*i))&3 for i in range(3))
    if sum(e)>3:
        continue
    for d in product(*(range(v+1) for v in e)):
        k = sum(d)
        if k not in (2,3):
            continue
        code = sum(a<<(2*i) for i,a in enumerate(d))
        f = prod(prod(range(v-a+1,v+1)) for v,a in zip(e,d))
        lower[z].append((code,f,4-sum(e) if k==2 else 0))

def pencil(mask,selected):
    columns = []
    rows = set()
    for i in selected:
        H = tableau(tabs[i],mask,True)
        assert {u:t for u,t in H.items() if u < (1<<36)} == tableau(tabs[i],mask,False)
        D = defaultdict(lambda:[0,0])
        for u,t in H.items():
            for j in range(7):
                h = 6*j
                for d,f,b in lower[(u>>h)&63]:
                    v,swaps,ties = orbit(u-(d<<h))
                    if ties & mask:
                        continue
                    a = -f*t if (swaps&mask).bit_count()%2 else f*t
                    entry = D[d,v]
                    entry[0] += a
                    entry[1] += b*a
        D = {k:v for k,v in D.items() if any(v)}
        rows.update(D)
        columns.append(D)
    keys = sorted(rows)
    idx = {k:i for i,k in enumerate(keys)}
    A = np.zeros((len(keys),len(selected)),dtype=np.int64)
    E = np.zeros_like(A)
    for j,D in enumerate(columns):
        for k,(a,b) in D.items():
            A[idx[k],j], E[idx[k],j] = a,b
    return A,E,np.array(keys,dtype=np.int64)

def profile(M):
    B = M%P
    ids = np.arange(len(B))
    R,J,det = [],[],1
    for j in range(B.shape[1]):
        k = len(R)
        candidates = np.flatnonzero(B[k:,j])
        if not len(candidates):
            continue
        i = k+int(candidates[0])
        B[[k,i]] = B[[i,k]]
        ids[[k,i]] = ids[[i,k]]
        R.append(int(ids[k]))
        J.append(j)
        p = int(B[k,j])
        det = det*p%P
        factors = B[k+1:,j:j+1]*pow(p,-1,P)%P
        B[k+1:,j:] = (B[k+1:,j:] - factors*B[k,j:])%P
    return R,J,det

def exact_classical(A,R):
    V = Matrix(A[R,:].tolist()).to_DM().nullspace().to_Matrix()
    vs = []
    for i in range(V.rows):
        v = list(map(int,V.row(i)))
        g = gcd(*v)
        vs.append([x//g for x in v])
    assert len(vs) == A.shape[1]-len(R)
    if vs:
        bound = int(np.abs(A).max())*A.shape[1]*max(abs(x) for v in vs for x in v)
        T = np.array(vs,dtype=np.int64 if bound < 2**63 else object).T
        assert not np.any(A@T)
    return len(R),len(vs)

for mask,expected in [(1,112),(3,92)]:
    sel = source(mask)
    assert len(sel) == expected
    A,E,rows = pencil(mask,sel)
    with tempfile.NamedTemporaryFile(prefix=f"s7-322-{mask}-",suffix=".npz",delete=False) as out:
        np.savez_compressed(out,A=A,E=E,rows=rows,selected=sel)
        print("mask",mask,"pencil",A.shape,"saved",out.name,flush=True)
    R,J,d0 = profile(A)
    S,I,d1 = profile(A+E)
    print("mod 65537 ranks and ordered pivot minors at 0,1:",
          (len(R),d0),(len(S),d1),flush=True)
    print("exact classical (rank,nullity):",exact_classical(A,R),flush=True)
    if len(S)>len(R):
        k = len(R)+1
        print("jump minor rows/cols:",S[:k],I[:k],
              "det mod 65537:",profile((A+E)[np.ix_(S[:k],I[:k])])[2],flush=True)
```
