```python
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
import numpy as np

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def run(s, Q):
    m = s // 2
    labels = [(x,y) for x in range(m+1) for y in range(m+1-x)]
    paths = [[(t & ((1 << r)-1)).bit_count() for r in range(s+1)] for t in range(1 << s)]
    def witnesses(a,b):
        x,t,y = a
        X,u,Y = b
        h = max(x+X, y+Y+t.bit_count()+u.bit_count()-s)
        return [r for r,(v,w) in enumerate(zip(paths[t],paths[u])) if v+w-r >= h]
    V = [(x,t,y) for x,y in labels for t in range(1 << s) if witnesses((x,t,y),(x,t,y))]
    top = [x+y == m for x,t,y in V]
    N = [1 << i for i in range(len(V))]
    for i,j in combinations(range(len(V)),2):
        if not (top[i] and top[j]) and witnesses(V[i],V[j]):
            N[i] |= 1 << j
            N[j] |= 1 << i
    twins = {}
    for i,nb in enumerate(N):
        twins.setdefault(nb,[]).append(i)
    G = list(twins.values())
    A = [sum(1 << j for j,g in enumerate(G) if i != j and N[h[0]] & (1 << g[0]))
         for i,h in enumerate(G)]
    count = Counter((x,y) for x,t,y in V)
    assert max(count.values()) < 256
    units = [sum(1 << (8*labels.index((V[k][0],V[k][2]))) for k in g) for g in G]
    full = (1 << len(G))-1
    universal = sum(1 << i for i,nb in enumerate(A) if nb | (1 << i) == full)
    hist = {}
    leaves = 0
    def visit(P,X,C,v):
        nonlocal leaves
        if not P:
            if not X:
                leaves += 1
                hist.setdefault(v,C)
            return
        pivot = max(bits(P|X),key=lambda i:(P&A[i]).bit_count())
        for i in bits(P & ~A[pivot]):
            b = 1 << i
            visit(P&A[i],X&A[i],C|b,v+units[i])
            P ^= b
            X |= b
    visit(full ^ universal,0,universal,sum(units[i] for i in bits(universal)))
    rows = sorted(v.to_bytes(len(labels),"little") for v in hist)
    H = np.array([list(row) for row in rows], dtype=np.int64)
    digest = sha256(b"".join(rows)).hexdigest()
    print("s",s,"label order",labels,"maximal cliques",leaves,"vectors",len(rows),"sha256",digest)

    def half(p,i):
        return sum(comb(p+2*i,j) for j in range(i+1))
    params = []
    for q in range(2,Q):
        for p in range(2,q+1):
            weights = [comb(p,x)*comb(q,y) for x,y in labels]
            L = sum(count[x,y]*w for (x,y),w in zip(labels,weights) if x+y<m)
            products = [2*half(p,i)*half(q,m-i) for i in range(m+1)]
            M = max(products)
            if 2*L > M:
                params.append((not any(a == b == M for a,b in zip(products,products[1:])),
                               q,p,M,L,weights))
    params.sort()
    results = []
    active = set()
    for k in range(0,len(params),64):
        block = params[k:k+64]
        W = np.array([rec[-1] for rec in block],dtype=np.int64)
        assert len(V)*int(W.max()) < 2**63
        scores = H @ W.T
        for j,(notie,q,p,M,L,weights) in enumerate(block):
            i = int(scores[:,j].argmax())
            best = int(scores[i,j])
            active.add(i)
            results.append((M-best,p,q,best,M,L,not notie))
            if best > M:
                chosen = [V[h] for g in bits(hist[int.from_bytes(rows[i],"little")]) for h in G[g]
                          if comb(p,V[h][0])*comb(q,V[h][2])]
                cert = [(i,j,min(witnesses(a,b))) for i,a in enumerate(chosen)
                        for j,b in enumerate(chosen[:i+1])]
                assert sum(comb(p,x)*comb(q,y) for x,t,y in chosen) == best
                print("GAIN (n,p,q), size, M:",(p+q+s,p,q),best,M)
                print("types (x,mask,y):",chosen,"pair cut witnesses:",cert)
                return
    from fractions import Fraction
    print("tested",len(results),"ties in product benchmark",sum(z[-1] for z in results),
          "instances tying benchmark with <=1 top",sum(z[0]==0 for z in results),
          "distinct winning rows used",len(active))
    print("fields: (M-best,p,q,best,M,L,adjacent product tie)")
    print("smallest absolute gaps",sorted(results)[:5])
    byratio = sorted(results,key=lambda z:(Fraction(-z[3],z[4]),z[1],z[2]))
    print("closest relative:",byratio[:4],"best/M",Fraction(byratio[0][3],byratio[0][4]))
    print("largest q:",max(results,key=lambda z:(z[2],z[1])))
    print("small symmetric cases:",[z for z in results if z[1]==z[2] and z[1]<=5])
    if not any(z[0]<0 for z in results):
        print("all residual upper bounds <= M")

for s,Q in ((5,41),(7,177)):
    run(s,Q)
```
