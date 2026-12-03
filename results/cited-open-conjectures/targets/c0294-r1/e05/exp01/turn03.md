```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from math import comb
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

r = 10
E = {n: list(combinations(range(n), 2)) for n in (4, 5)}
def mat(n, g):
    a = np.zeros((n,n), dtype=int)
    for k,(u,v) in enumerate(E[n]):
        a[u,v] = g >> k & 1
        a[v,u] = 1-a[u,v]
    return a
@lru_cache(None)
def canon(n,g):
    a = mat(n,g)
    L = [(sum(int(a[p[i],p[j]]) << k for k,(i,j) in enumerate(E[n])), p)
         for p in permutations(range(n))]
    m = min(x for x,p in L)
    return m, [p for x,p in L if x==m]
types = sorted({canon(4,g)[0] for g in range(64)})
types5 = sorted({canon(5,g)[0] for g in range(1024)})
pairs = list(combinations_with_replacement(range(16),2))
F = len(types)*len(pairs)
Z = len(types5)
prof = [p for p in combinations_with_replacement(range(r+1),4) if sum(p)==2*r]
P = len(prof)
n = F+Z+P
def col(t,i):
    return types.index(t)*len(pairs)+i

# Six-vertex flags: the four singletons in canonical order, and two
# unordered anchors with outgoing masks x,y. Enforce that their one-anchor
# marginals are the actual deletion marginals of unrooted five-types.
M = np.zeros((len(types),16,n))
for j,g in enumerate(types5):
    a = mat(5,g)
    for v in range(5):
        rem = [z for z in range(5) if z!=v]
        m = sum(int(a[rem[i],rem[k]]) << h for h,(i,k) in enumerate(E[4]))
        t,ps = canon(4,m)
        for p in ps:
            b = sum(int(a[v,rem[p[i]]]) << i for i in range(4))
            M[types.index(t),b,F+j] -= 1/(5*len(ps))
B = np.zeros((4,3,n))   # A singleton beats h other singletons and j anchors.
C = np.zeros((3,n))
blocks = []
for k,t in enumerate(types):
    a = mat(4,t)
    paths = [p for p in permutations(range(4)) if all(a[i,j] for i,j in zip(p,p[1:]))]
    cyc = next((p for p in paths if a[p[-1],p[0]]),None)
    bins = paths if cyc is None else [cyc[i:]+cyc[:i] for i in range(4)]
    def through(x,y,p):
        return bool((x >> p[0])&1) and not ((y >> p[-1])&1)
    H = np.zeros((17,17,len(pairs)))
    for i,(x,y) in enumerate(pairs):
        f = col(t,i)
        M[k,x,f] += .5
        M[k,y,f] += .5
        for v in range(4):
            B[a[v].sum(),2-((x>>v)&1)-((y>>v)&1),f] += .25
        fw = any(through(x,y,p) for p in paths)
        bw = any(through(y,x,p) for p in paths)
        shared = any(through(x,x,p) and through(y,y,p) for p in bins)
        assert not shared or (fw and bw)
        C[:,f] = [shared,fw and bw,fw or bw]
        # Joint moment matrix for (1, frequencies of all 16 masks)
        # in a full T with r actual anchors, sampling labels twice
        # without replacement for the observed two-anchor flag.
        H[0,0,i] = 1
        for z in (x,y):
            H[0,z+1,i] += .5
            H[z+1,0,i] += .5
            H[z+1,z+1,i] += .5/r
        H[x+1,y+1,i] += (r-1)/(2*r)
        H[y+1,x+1,i] += (r-1)/(2*r)
    blocks.append(H)

qrow = np.zeros(n)
for l,d in enumerate(prof):
    p = [1]
    for v in d:
        p = np.convolve(p,[comb(r-v,2),v*(r-v),comb(v,2)])
    qrow[F+Z+l] = (4*(p[0]+p[1]+p[7]+p[8])+p[2]+p[6])/comb(r,2)**4
    for i,u in enumerate(d):
        s = [1]
        for j,v in enumerate(d):
            if j!=i:
                s = np.convolve(s,[r-v,v])
        for h in range(4):
            for j in range(3):
                B[h,j,F+Z+l] -= s[h]*comb(u,j)*comb(r-u,2-j)/(4*r**3*comb(r,2))

norm = np.zeros((1,n))
norm[0,F:F+Z] = 1
eq = csr_matrix(np.vstack((M.reshape(-1,n),B.reshape(-1,n),norm)))
rhs = np.r_[np.zeros(eq.shape[0]-1),1]
ineq = csr_matrix(-qrow.reshape(1,-1))
ub = np.array([-.4])

# For a matching of disjoint T, if one T admits both directions, no
# other T may admit even one direction. Thus P(any)+(r-1)P(both)<=1;
# same inequality if "both" is weakened to "share an eligible bin".
for name,obj,limit in [
    ("shared eligible bin", C[0], 1/r),
    ("either direction + 9*shared bin", C[2]+(r-1)*C[0], 1),
    ("either direction + 9*both directions", C[2]+(r-1)*C[1], 1)
]:
    for iteration in range(26):
        res = linprog(obj,A_eq=eq,b_eq=rhs,A_ub=ineq,b_ub=ub,
                      bounds=(0,None),method="highs")
        assert res.success, res.message
        if iteration in (0,5,15,25) or res.fun > limit+1e-7:
            print(name,"iteration",iteration,"lower bound diagnostic",round(res.fun,9),
                  "no-merger cap",limit,flush=True)
        if res.fun > limit+1e-7:
            break
        cuts = []
        for k,H in enumerate(blocks):
            sl = slice(k*len(pairs),(k+1)*len(pairs))
            # Force every true local histogram moment matrix to be PSD.
            S = np.einsum("abi,i->ab",H,res.x[sl])
            vals,vecs = np.linalg.eigh(S)
            for i in np.flatnonzero(vals < -1e-6):
                u = vecs[:,i]
                row = np.zeros(n)
                row[sl] = -np.einsum("a,abi,b->i",u,H,u)
                cuts.append(row)
        if not cuts:
            print("No separated PSD cuts; objective",res.fun,flush=True)
            break
        ineq = vstack((ineq,csr_matrix(cuts)),format="csr")
        ub = np.r_[ub,np.zeros(len(cuts))]
    print("Final diagnostic (not a certificate):",res.fun,
          "moments shared/both/any",C@res.x,flush=True)
```
