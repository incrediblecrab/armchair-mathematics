```python
from itertools import product, combinations
from functools import reduce
from math import comb, factorial, gcd
from collections import defaultdict, Counter
from pathlib import Path
import tempfile
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

out = Path(tempfile.mkdtemp(prefix="freedom_chow_"))
print("Newton coefficient tables:", out, flush=True)

def transfers(i):
    n, m = 1 << (i-1), 1 << (i-2)
    rows, cols, vals = ([[] for _ in range(i)] for _ in range(3))
    for mask in range(n):
        ranks = [j for j in range(1, i) if mask & (1 << (j-1))]
        gaps = [b-a for a,b in zip([0]+ranks, ranks)]
        counts = defaultdict(int)
        for h in product(*(range(g+1) for g in gaps)):
            j = oldmask = 0
            ways = 1
            for a, inc in zip(ranks, h):
                j += inc
                ways *= comb(j, inc)
                oldrank = a-j
                if 0 < oldrank < i-1:
                    oldmask |= 1 << (oldrank-1)
            counts[j, oldmask] += ways
        for (j, oldmask), ways in counts.items():
            # binom(1+s,j) = binom(s,j) + binom(s,j-1).
            for k in ((j,j-1) if j else (0,)):
                rows[k].append(mask)
                cols[k].append(oldmask)
                vals[k].append(ways)
    return [csr_matrix((vals[k], (rows[k],cols[k])), shape=(n,m),
                       dtype=np.int64) for k in range(i)]

def flag_to_gamma(r):
    n, d = 1 << (r-1), (r-1)//2
    W = np.zeros((n,d+1), dtype=np.int64)
    for s in range(n//2):
        if s & (s << 1):
            continue
        c = (n-1) ^ s
        a = c
        while True:
            W[a, s.bit_count()] += (-1)**((c^a).bit_count())
            if not a:
                break
            a = (a-1) & c
    return W

def coefficient_table(r, A):
    # Every transfer path uses at most r-1 marked elements: each Boolean
    # increment subtracts that many ranks from the remaining old chain.
    # Absolute intermediate sums are bounded by the unsigned flag transform
    # on <= 2r-1 points. A full proper flag is specified by r-1 ordered points.
    W = flag_to_gamma(r)
    bound = (factorial(2*r-1)//factorial(r)) * max(map(int,np.abs(W).sum(axis=0)))
    assert bound < 2**63
    mid = (r+1)//2
    pref, F = [()], np.ones((1,1), dtype=np.int64)
    for i in range(2,mid+1):
        keys, blocks = [], []
        for k,T in enumerate(A[i]):
            B = T @ F
            keep = np.flatnonzero(B.any(axis=0))
            keys.extend(pref[j]+(k,) for j in keep)
            blocks.append(B[:,keep])
        pref, F = keys, np.concatenate(blocks, axis=1)
    suf, B = [()], W[:,None,:]
    d1 = W.shape[1]
    for i in range(r,mid,-1):
        keys, blocks = [], []
        flat = np.ascontiguousarray(B.reshape(B.shape[0],-1))
        for k,T in enumerate(A[i]):
            C = (T.T.tocsr() @ flat).reshape(T.shape[1],len(suf),d1)
            keep = np.flatnonzero(C.any(axis=(0,2)))
            keys.extend((k,)+suf[j] for j in keep)
            blocks.append(C[:,keep,:])
        suf, B = keys, np.concatenate(blocks, axis=1)
    C = (F.T @ B.reshape(B.shape[0],-1)).reshape(len(pref),len(suf),d1)
    p,q = np.nonzero(C.any(axis=2))
    K = np.array([pref[a]+suf[b] for a,b in zip(p,q)],dtype=np.int8)
    G = C[p,q]
    assert int(K.sum(axis=1).max()) <= r-1
    base = list(map(int,G[np.flatnonzero(~K.any(axis=1))[0]]))
    H = [sum(v*comb(r-1-2*j,h-j) for j,v in enumerate(base)
             if 0 <= h-j <= r-1-2*j) for h in range(r)]
    E = [1]
    for n in range(2,r+1):
        E = [(h+1)*(E[h] if h<len(E) else 0)
             + (n-h)*(E[h-1] if h else 0) for h in range(n)]
    assert H == E
    return K,G,base

def hom(g,p,q):
    n = len(g)-1
    return sum(a*p**j*q**(n-j) for j,a in enumerate(g))

cuts = {9:[(-9,4),(-1,5),(-1,53)],
        11:[(-17,5),(-3,8),(-1,15),(-1,232)]}

def strict(g, cut):
    d = len(g)-1
    return (g[0]>0 and g[-1]>0 and
            all((-1)**(d-j)*hom(g,p,q)>0 for j,(p,q) in enumerate(cut,1)))

def certify(g,cut):
    if strict(g,cut):
        return "common cuts"
    t = sp.Symbol("t")
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
    Q = P.sqf_part()
    if Q.count_roots(-sp.oo,sp.oo) < Q.degree():
        return "NONREAL"
    if Q.count_roots(0,sp.oo) and Q.eval(0)!=0:
        return "POSITIVE"
    return "Sturm real"

A = {i:transfers(i) for i in range(2,12)}
for r in (9,11):
    K,G,base = coefficient_table(r,A)
    np.savez_compressed(out/f"r{r}.npz", K=K, G=G)
    coeffs = {}
    groups = defaultdict(list)
    for k,g in zip(K.tolist(),G.tolist()):
        content = reduce(gcd,g)
        primitive = tuple(x//content for x in g)
        coeffs.setdefault(primitive,tuple(k))
        support = tuple(j+2 for j,h in enumerate(k) if h)
        groups[support].append((tuple(h for h in k if h),g))
    cut = cuts[r]
    d = (r-1)//2
    print("\nrank",r,"nonzero Newton terms",len(K),"primitive vectors",len(coeffs),
          "Boolean gamma",base,flush=True)
    for j,(p,q) in enumerate(cut,1):
        signs = Counter()
        for g in coeffs:
            v = (-1)**(d-j)*hom(g,p,q)
            signs[(v>0)-(v<0)] += 1
        print("cut",p,q,"signed primitive counts",dict(sorted(signs.items())))
    print("negative endpoint coefficients",
          sum(g[0]<0 or g[-1]<0 for g in coeffs))

    stats = Counter()
    failures = []
    example = None
    for m in (3,4):
        for pos in combinations(range(1,r+1),m):
            for reverse in (False,True):
                ws = list(range(1,m+1))
                if reverse:
                    ws.reverse()
                w = dict(zip(pos,ws))
                c = dict(zip(pos,range(1,m+1)))
                N = 3
                g = [0]*(d+1)
                lead = [0]*(d+1)
                highest = -1
                for size in range(m+1):
                    for sub in combinations(pos,size):
                        for exps,v in groups.get(sub,()):
                            weight = 1
                            power = 0
                            num,den = factorial(r-1),1
                            for a,e in zip(sub,exps):
                                weight *= comb(c[a]*N**w[a],e)
                                power += w[a]*e
                                num *= c[a]**e
                                den *= factorial(e)
                            for j in range(d+1):
                                g[j] += weight*v[j]
                            if power >= highest:
                                if power > highest:
                                    highest,lead = power,[0]*(d+1)
                                assert num%den == 0
                                for j in range(d+1):
                                    lead[j] += (num//den)*v[j]
                assert any(lead)
                for label,v in (("finite",g),("leading",lead)):
                    cert = certify(v,cut)
                    stats[label,cert] += 1
                    if cert in ("NONREAL","POSITIVE") and len(failures)<5:
                        failures.append((label,pos,ws,highest,v))
                if m==4 and pos==(2,4,6,r) and not reverse:
                    example=(pos,ws,g,highest,lead)
    print("multiscale tests",dict(stats),"failures",failures,
          "\nexample (positions, weights, G at N=3, leading degree, (r-1)! times leading G)",
          example,flush=True)
```
