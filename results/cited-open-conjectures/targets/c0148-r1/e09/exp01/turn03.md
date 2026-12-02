```python
from collections import Counter
from tempfile import NamedTemporaryFile
import gzip, pickle, time
import numpy as np

with open("wilson_complements_88x7nj_w.pickle", "rb") as f:
    jobs, cache = pickle.load(f)

def cells(p):
    return Counter((w-j-1, 1+sum(v>j for v in p[i+1:]))
                   for i,w in enumerate(p) for j in range(w))

def comp(p,N,L):
    return tuple(y for y in (L-x for x in reversed(p+(0,)*(N-len(p)))) if y)

def multiply(F,a,b):
    H,W = F.shape
    G = np.zeros((H+b,W+a),dtype=object)
    G[:H,:W] = F
    G[b:,a:] -= F
    return G

def divide(F,a,b):
    H,W = F.shape
    assert b > 0 and H > b and W > a
    for j in range(b,H):
        F[j,a:] += F[j-b,:W-a]
    assert not F[H-b:,:].any()
    assert not a or not F[:H-b,W-a:].any()
    return F[:H-b,:W-a].copy()

start = time.monotonic()
records = []
terms_total = max_l1 = positive_size = negative_size = zero_size = 0
resonances = Counter()
for r,js in jobs.items():
    c = cells(r)
    A = sum(a*v for (a,b),v in c.items())
    T = sum(b*v for (a,b),v in c.items())
    sources = {}
    for p,terms in cache[r].items():
        F = np.zeros((T+1,A+1),dtype=object)
        for a,b,z in terms:
            F[b,a] = z
        sources[p] = F
    for N,L,u in js:
        cu = cells(u)
        plus,minus = cu-c,c-cu
        n = sum(u)
        D = sum(a*v for (a,b),v in cu.items())
        B = sum(b*v for (a,b),v in cu.items())
        block = []
        for m in {a//b for a,b in minus if a and a%b==0}:
            order = sum(v for (a,b),v in plus.items() if a==m*b)
            order -= sum(v for (a,b),v in minus.items() if a==m*b)
            resonances[(order>0)-(order<0)] += 1
        for p,F0 in sources.items():
            if len(p)>N:
                continue
            F = F0.copy()
            for a,b in plus.elements():
                F = multiply(F,a,b)
            for a,b in minus.elements():
                F = divide(F,a,b)
            assert F.shape == (B+1,D+1)
            assert np.array_equal(F,(-1)**n*F[::-1,::-1])
            l1 = int(np.abs(F).sum())
            max_l1 = max(l1,max_l1)
            assert l1 < 2**63
            G = F.astype(np.int64)
            assert np.array_equal(F,G)
            terms_total += np.count_nonzero(G)
            positive_size += bool(np.any(G>0))
            negative_size += bool(np.any(G<0))
            zero_size += not np.any(G)
            block.append((comp(p,N,L),G))
        records.append((r,N,L,u,block))
with NamedTemporaryFile(prefix="wilson_generic_mu_",suffix=".pkl.gz",dir=".",delete=False) as out:
    with gzip.GzipFile(fileobj=out,mode="wb",compresslevel=1) as gz:
        pickle.dump(records,gz,protocol=5)
    print("generic complement cache:",out.name)
print("rectangles, targets, nonzero bivariate terms:",len(records),
      sum(len(rec[-1]) for rec in records),terms_total)
print("targets with positive terms, with negative terms, identically zero:",
      positive_size,negative_size,zero_size)
print("max bivariate l1 norm:",max_l1)
print("raw denominator resonances by sign of net cell-factor vanishing order:",dict(resonances))
print("elapsed seconds:",round(time.monotonic()-start,1))
```
