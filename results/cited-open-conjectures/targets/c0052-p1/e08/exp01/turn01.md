```python
from functools import cache
from math import comb
from collections import Counter
import numpy as np

# Basis element (a,b,c): (x-1)^a times the sum over DISTINCT
# permutations of y^b z^c. Matrices have input states as rows.
B = [[(a,b,c) for a in range(5) for b in range(e,9,2)
      for c in range(b,9,2) if 2*a+b+c <= 8] for e in (0,1)]
ix = [{s:i for i,s in enumerate(bank)} for bank in B]

@cache
def DO(v,h):
    return comb(v+h,h), (comb(v+h-1,h-1) if h else 0)

@cache
def transition(k,b,c,r,d,e):
    # Coefficient of x^s y^d z^e in [u^r] U^k V^b W^c.
    s = k+b+c+r-d-e
    twice = (d+e-b-c, b+r-d, c+r-e)
    if s < 0 or any(v < 0 or v%2 for v in twice):
        return 0
    D,O = DO(s,twice[0]//2)
    F,P = DO(d,twice[1]//2)
    G,R = DO(e,twice[2]//2)
    return D*F*G-D*P*R-O*F*R-O*P*G-2*O*P*R

@cache
def E(r,par):
    out = B[par^(r%2)]
    M = np.zeros((len(B[par]),len(out)),dtype=object)
    for i,(a,b,c) in enumerate(B[par]):
        for l,(j,d,e) in enumerate(out):
            if 2*j+d+e < 2*a+b+c:
                continue
            for k in range(a+1):
                s = k+b+c+r-d-e
                if s < j:
                    continue
                v = transition(k,b,c,r,d,e)
                if b != c:
                    v += transition(k,c,b,r,d,e)
                M[i,l] += (-1)**(a-k)*comb(a,k)*comb(s,j)*v
    assert np.all(M >= 0)
    return M

start = np.zeros(len(B[0]),dtype=object)
start[ix[0][(0,0,0)]] = start[ix[0][(1,0,0)]] = 1

def prefix(w):
    f,par = start,0
    for r in w:
        f = f @ E(r,par)
        par ^= r%2
    return f

check = prefix((2,2))
assert [check[ix[0][s]] for s in [(0,0,2),(0,0,4),(0,2,2)]] == [3,1,10]

targets = [ix[0][s] for s in [(0,0,8),(0,2,6),(0,4,4)]]
F = np.zeros(len(B[0]),dtype=object)
F[targets] = [62,-8,1]

# For each tail beta, pull the final functional back through its blocks.
words = [[()]]
dual = [F.reshape(-1,1)]
for n in range(1,12):
    words.append([(r,)+w for r in range(1,n+1) for w in words[n-r]])
    dual.append(np.concatenate([E(r,n%2) @ dual[n-r]
                                for r in range(1,n+1)],axis=1))
assert sum(map(len,words)) == 2048
print("basis sizes and tail count:", list(map(len,B)), sum(map(len,words)))
for n in (8,10):
    v = list(start @ dual[n])
    lo,hi = min(v),max(v)
    print("base",n,"words",len(v),"Q(-8) range",lo,hi,
          "maximizer",words[n][v.index(hi)],"positive",sum(x>0 for x in v))

# For r >= 12 of fixed parity each entry of E is a polynomial in
# floor(r/2) of degree <= 12. Indeed hx=(d+e-b-c)/2 is fixed.
# The three determinant columns have degrees <= hx,d,e respectively;
# the remaining factor binom(s,j) has degree j, and hx+d+e+j <= 12.
# All binomial tops are in their polynomial regime here, or hx<0
# gives the identically zero transition.
D = 12
@cache
def newton_matrices(r0,par):
    row = [E(r0+2*k,par) for k in range(D+3)]
    result = []
    for order in range(D+1):
        result.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    assert all(np.all(m == 0) for m in row)
    return result

counts = Counter()
fail = []
negmax = {}
maxorder = -1
def record(mat,kind,n,r,par,k=None):
    counts[kind,"total"] += mat.size
    pos = np.flatnonzero(mat > 0)
    counts[kind,"positive"] += len(pos)
    counts[kind,"zero"] += int(np.count_nonzero(mat == 0))
    neg = mat[mat < 0]
    if neg.size:
        z = max(neg)
        negmax[kind] = max(z,negmax.get(kind,z))
    for loc in pos[:3]:
        i,l = divmod(int(loc),mat.shape[1])
        if len(fail) < 20:
            fail.append((kind,r,k,words[n][l],B[par][i],mat[i,l]))

for n in range(12):
    for r in range(12-n,12):
        par = (n+r)%2
        record(E(r,par) @ dual[n],"initial",n,r,par)
    for r0 in (12,13):
        par = (n+r0)%2
        for k,m in enumerate(newton_matrices(r0,par)):
            v = m @ dual[n]
            record(v,"Newton",n,r0,par,k)
            if np.any(v != 0):
                maxorder = max(maxorder,k)
print("sign counts:",dict(counts))
print("largest strictly negative entries:",negmax,"highest nonzero Newton order:",maxorder)
print("positive entries (kind, r or tail origin, difference order, beta, input, value):",fail)

# A positive difference alone is not a separator violation. If the
# basis certificate fails, also test the actual values and reachable
# prefixes, keeping these separate from failures of real-rootedness.
if fail:
    pref = []
    for par in (0,1):
        ww = [w for n in range(par,10,2) for w in words[n]]
        pref.append((ww,np.array([prefix(w) for w in ww],dtype=object)))
    basis_bad = reach_tests = 0
    witness = None
    for n in range(12):
        for r in range(12-n,40):
            par = (n+r)%2
            val = E(r,par) @ dual[n]
            bad = np.flatnonzero(np.any(val>0,axis=0))
            basis_bad += len(bad)
            if len(bad) and witness is None:
                ww,P = pref[par]
                test = P @ val[:,bad]
                reach_tests += test.size
                hits = np.argwhere(test>0)
                if len(hits):
                    i,j = map(int,hits[0])
                    w = ww[i]+(r,)+words[n][int(bad[j])]
                    A,H,C = prefix(w)[targets]
                    witness = (w,sum(w)//2-4,(A,H,C,H,A),62*A-8*H+C)
    print("actual failing basis suffixes up to r=39:",basis_bad,
          "reachable tests on those suffixes:",reach_tests)
    print("reachable separator witness:",witness)
    if witness:
        import sympy as sp
        t = sp.Symbol("t")
        S = sp.Poly.from_list(list(witness[2]),gens=t)
        print("exact real isolators with multiplicities:",S.intervals(),
              "real-root count including multiplicity:",sum(m for _,m in S.intervals()))
```
