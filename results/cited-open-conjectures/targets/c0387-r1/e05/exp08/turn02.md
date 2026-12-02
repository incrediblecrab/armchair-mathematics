```python
from itertools import combinations, permutations
from collections import Counter
from math import comb, prod
import numpy as np
from scipy.sparse import csr_matrix

def comps(q, w):
    if w == 1:
        yield (q,)
    else:
        for i in range(q+1):
            for tail in comps(q-i, w-1):
                yield (i,) + tail

def bits(x):
    return sum((v & 1) << i for i,v in enumerate(x))

def endpoint_tables(q, nmax):
    # C = totals on 12,34,56. E = values on lanes 2,4,6.
    # C and E together determine the entire six-lane state.
    C = list(comps(q, 3))
    E = [x[:3] for x in comps(q, 4)]
    ci = {c:i for i,c in enumerate(C)}
    ei = {e:i for i,e in enumerate(E)}
    I = np.zeros((len(C),64), dtype=np.int64)
    F = np.zeros((64,len(E)), dtype=np.int64)
    row, col, weight = [], [], []
    for x in comps(q,6):
        c = ci[x[0]+x[1], x[2]+x[3], x[4]+x[5]]
        e = ei[x[1],x[3],x[5]]
        p = bits(x)
        I[c,p] += 1
        F[p,e] += 1
        row.append(e)
        col.append(c)
        # 13 redistributes in x1+x3+1 ways, then 135 forgets that split.
        weight.append(x[0]+x[2]+1)
    K = csr_matrix((np.array(weight,dtype=np.int64),(row,col)), shape=(len(E),len(C)))
    J = csr_matrix((np.ones(len(row),dtype=np.int64),(col,row)), shape=(len(C),len(E)))
    F = csr_matrix(F)
    assert K.nnz == J.nnz == len(row) == comb(q+5,5)
    bound = comb(q+5,5) * ((q+1)**4 * comb(q+2,2))**nmax
    residues = []
    M = 1
    for m in (2**40, 2**40-1, 2**40+1):
        for op in (K,J,F):
            assert int(op.sum(axis=1).max()) * m < 2**63
        D = I
        result = []
        for n in range(1,nmax+1):
            T = (K @ D) % m
            result.append((F @ T) % m)
            if n < nmax:
                D = (J @ T) % m
        residues.append((m,result))
        M *= m
        if M > bound:
            break
    assert M > bound
    tables = []
    for n in range(nmax):
        H = sum((M//m)*pow(M//m,-1,m)*R[n].astype(object) for m,R in residues) % M
        assert int(H.sum()) <= comb(q+5,5)*((q+1)**4*comb(q+2,2))**(n+1)
        tables.append(H)
    return tables

def brute(q,n):
    X = list(comps(q,6))
    idx = {x:i for i,x in enumerate(X)}
    D = [[0]*64 for x in X]
    for i,x in enumerate(X):
        D[i][bits(x)] = 1
    for gate in ((0,1),(2,3),(4,5),(0,2),(0,2,4))*n:
        T = [[0]*64 for x in X]
        for x,v in zip(X,D):
            for y in comps(sum(x[j] for j in gate),len(gate)):
                z = list(x)
                for j,u in zip(gate,y):
                    z[j] = u
                a = T[idx[tuple(z)]]
                for i,b in enumerate(v):
                    a[i] += b
        D = T
    H = np.zeros((64,64),dtype=object)
    for x,v in zip(X,D):
        H[bits(x)] += v
    return H

for q,val in enumerate((1,36,480,3788)):
    assert int(endpoint_tables(q,1)[0].sum()) == val
Hs = {n:[] for n in (1,2,3)}
for k in range(12):
    active = [n for n in Hs if k <= (3+6*n)//2+1]
    tables = endpoint_tables(2*k,3)
    for n in active:
        H = tables[n-1]
        if k == 1:
            assert np.array_equal(H,brute(2,n))
        Hs[n].append(H)

def gamma(L,d,s):
    G = []
    for i in range(s//2+1):
        h = sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1))
        G.append(h - sum(v*comb(s-2*a,i-a) for a,v in enumerate(G)))
    h = [sum(v*comb(s-2*a,j-a) for a,v in enumerate(G) if a<=j<=s-a)
         for j in range(s+1)]
    k = len(L)-1
    assert sum(h[j]*comb(k-j+d,d) for j in range(min(k,s)+1)) == L[-1]
    return tuple(G)

lanes = tuple(range(6))
pats = np.array([p for p in range(64) if p.bit_count()%2==0])
# Flatten H in (output pattern, input pattern) order.
match = {(a,b): (((pats[:,None]>>b) ^ (pats[None,:]>>a)) & 1).ravel()==0
         for a in lanes for b in lanes}
counts = {n:np.stack([H[np.ix_(pats,pats)].ravel() for H in Hs[n]],axis=1) for n in Hs}
best = {n:None for n in Hs}
hits = []
for r in range(1,7):
    freq = {n:Counter() for n in Hs}
    for aa in combinations(lanes,r):
        for bb in permutations(lanes,r):
            ok = np.logical_and.reduce([match[a,b] for a,b in zip(aa,bb)])
            for n in Hs:
                L = tuple(map(int,counts[n][ok].sum(axis=0)))
                g = gamma(L,5+6*n,3+6*n)
                freq[n][g] += 1
                row = (g[-1],g,aa,bb,L)
                if best[n] is None or row < best[n]:
                    best[n] = row
                if min(g)<0 and len(hits)<8:
                    hits.append((n,row))
    for n,f in freq.items():
        print("n,r,cases,profiles,min_nonconstant,top_range,zero_cases,negative_cases:",
              n,r,f.total(),len(f),min(min(g[1:]) for g in f),
              (min(g[-1] for g in f),max(g[-1] for g in f)),
              sum(v for g,v in f.items() if 0 in g),
              sum(v for g,v in f.items() if min(g)<0),flush=True)
for n,row in best.items():
    print("minimum top: n,(top,gamma,input lanes 0-based,paired output lanes,L):",n,row)
print("negative examples:",hits)
```
