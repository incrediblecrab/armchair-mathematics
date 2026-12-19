```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

r = 10
E = {n: list(combinations(range(n), 2)) for n in (4, 5)}

@lru_cache(None)
def matrix(n, mask):
    a = [[0]*n for _ in range(n)]
    for i, (u, v) in enumerate(E[n]):
        a[u][v] = (mask >> i) & 1
        a[v][u] = 1-a[u][v]
    return a

@lru_cache(None)
def canonical(n, mask):
    a = matrix(n, mask)
    def enc(p):
        return sum(a[p[i]][p[j]] << k for k, (i,j) in enumerate(E[n]))
    opts = [(enc(p), p) for p in permutations(range(n))]
    m = min(x for x, p in opts)
    return m, tuple(p for x, p in opts if x == m)

@lru_cache(None)
def paths(t):
    a = matrix(4, t)
    pp = [p for p in permutations(range(4))
          if all(a[i][j] for i,j in zip(p,p[1:]))]
    cyc = next((p for p in pp if a[p[-1]][p[0]]), None)
    if cyc is not None:
        return [cyc[i:] + cyc[:i] for i in range(4)]
    return pp

def signature(t, bits):
    return sum(1 << i for i,p in enumerate(paths(t))
               if (bits >> p[0]) & 1 and not (bits >> p[-1]) & 1)

types4 = sorted({canonical(4, j)[0] for j in range(64)})
types5 = sorted({canonical(5, j)[0] for j in range(1024)})
sigs = {t: sorted({signature(t,b) for b in range(16)}) for t in types4}
flags = [(t,s) for t in types4 for s in sigs[t]]
fi = {f:i for i,f in enumerate(flags)}
F = len(flags)
Z = len(types5)

# The distribution of (T type, eligibility signature of one anchor) is
# determined by the unrooted five-vertex type. Average over all anchor
# classes and over relabelings realizing the canonical four-vertex type.
D = np.zeros((F,Z))
V = np.zeros((5,Z))
for j,g in enumerate(types5):
    a = matrix(5,g)
    for x in range(5):
        rem = [v for v in range(5) if v != x]
        m = sum(a[rem[u]][rem[v]] << k for k,(u,v) in enumerate(E[4]))
        t, perms = canonical(4,m)
        for p in perms:
            b = sum(a[x][rem[p[i]]] << i for i in range(4))
            D[fi[t,signature(t,b)],j] += 1/(5*len(perms))
        V[sum(a[x]),j] += 1/5
assert np.allclose(D.sum(axis=0),1) and np.allclose(V.sum(axis=0),1)

def compositions(n,k):
    for bars in combinations(range(n+k-1),k-1):
        p = (-1,)+bars+(n+k-1,)
        yield tuple(b-a-1 for a,b in zip(p,p[1:]))

cols, costs = [], []
for t in types4:
    ss = sigs[t]
    n = np.asarray(list(compositions(r,len(ss))),dtype=np.int32)
    hit = (np.bitwise_and.outer(ss,ss) != 0).astype(np.int32)
    # Count each pair once even if it shares two or three eligible bins.
    good = ((n * (n @ hit)).sum(axis=1) - n @ hit.diagonal()) // 2
    assert min(good) >= 0 and max(good) == comb(r,2)
    rows = np.zeros((F,len(n)),dtype=np.int16)
    for k,s in enumerate(ss):
        rows[fi[t,s]] = n[:,k]
    cols.append(csr_matrix(rows))
    costs.extend(good.tolist())
N = len(costs)

profiles, degree_counts, qvalues = [], [], []
for d in combinations(range(r+4),4):
    ds = tuple(v-i for i,v in enumerate(d))
    if sum(ds) != 2*r:
        continue
    f,p = [1],[1]
    for v in ds:
        f = np.convolve(f,[r-v,v])
        p = np.convolve(p,[comb(r-v,2),v*(r-v),comb(v,2)])
    profiles.append(ds)
    degree_counts.append(f)
    qvalues.append(4*(p[0]+p[1]+p[7]+p[8])+p[2]+p[6])
P = len(profiles)
assert P == 55 and max(qvalues) == 1710000
print("r=10; local eligibility histogram columns:",N,
      "unrooted five-types:",Z,"degree profiles:",P,flush=True)

# Variables: distribution of local histograms, distribution of 5-types,
# and distribution of regular vertex profiles. These are necessary
# conditions, not sufficient conditions for an orientation.
A = vstack([
    hstack(cols+[csr_matrix(-r*D),csr_matrix((F,P))]),
    hstack([csr_matrix((5,N)),csr_matrix(V),
            csr_matrix(-np.asarray(degree_counts).T/r**4)]),
    csr_matrix(np.r_[np.zeros(N),np.ones(Z),np.zeros(P)][None,:])
],format="csr")
b = np.r_[np.zeros(F+5),1.]
c = np.r_[costs,np.zeros(Z+P)]
qu = csr_matrix(np.r_[np.zeros(N+Z),-np.array(qvalues)/comb(r,2)**4][None,:])
print("If there is no bin merger, mean good anchor pairs per T is at most",
      f"{comb(r,2)}/{r}.",flush=True)
for useQ in [False,True]:
    sol = linprog(c,A_eq=A,b_eq=b,A_ub=qu if useQ else None,
                  b_ub=[-0.4] if useQ else None,method="highs")
    assert sol.success, sol.message
    print("LP diagnostic, logged Q constraint =",useQ,
          "minimum mean good pairs =",sol.fun,
          "nonzero 5-type masses =",[(g,round(x,6)) for g,x in
          zip(types5,sol.x[N:N+Z]) if x>1e-8],flush=True)

# Independently fix the uniform labelled 5-tournament frequencies and
# compute the collision minimum; distinguish slack in the packing bound
# from slack caused by lack of information about 5-type frequencies.
freq = Counter(canonical(5,m)[0] for m in range(1024))
bounds = [(0,None)]*N + [(freq[g]/1024,)*2 for g in types5] + [(0,None)]*P
sol = linprog(c,A_eq=A,b_eq=b,A_ub=qu,b_ub=[-0.4],bounds=bounds,method="highs")
assert sol.success, sol.message
print("Uniform labelled 5-type frequencies, LP minimum mean good pairs:",sol.fun)
```
