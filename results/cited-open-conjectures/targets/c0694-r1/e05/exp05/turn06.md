```python
from functools import lru_cache
from itertools import combinations
from math import prod
import numpy as np
import sympy as sp

# Independent construction: canonicalize an UNORDERED partition directly.
# Group affine maps by the image of a single four-point block.
D = {sum(1 << i for i in t): t for t in combinations(range(16), 4)}
bases = []
for a in range(1,16):
    for b in range(1,16):
        if b == a: continue
        s = (0,a,b,a^b)
        for c in range(1,16):
            if c in s: continue
            h = s + tuple(x^c for x in s)
            for d in range(1,16):
                if d not in h: bases.append(h + tuple(x^d for x in h))
G = (np.array(bases,np.uint8)[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
B = np.left_shift(np.uint16(1),G)
I = np.left_shift(np.uint16(1),np.argsort(G,axis=1).astype(np.uint8))
trans = {}
for r in (0x000f,0x0017):
    out = np.bitwise_or.reduce(B[:,D[r]],axis=1)
    order = np.argsort(out)
    values, first = np.unique(out[order],return_index=True)
    for m,ix in zip(values,np.split(order,first[1:])):
        assert int(m) not in trans
        trans[int(m)] = (r,ix)
assert set(trans)==set(D)

@lru_cache(None)
def canon(p):
    rmin = min(trans[m][0] for m in p)
    best = None
    for m in p:
        r,ix = trans[m]
        if r != rmin: continue
        v = I[ix]
        s = np.stack([np.bitwise_or.reduce(v[:,D[k]],axis=1) for k in p if k!=m],axis=1)
        s.sort(axis=1)
        # Lexicographic minimum of the other three sorted masks.
        h = (s[:,0].astype(np.uint64)<<32) | (s[:,1].astype(np.uint64)<<16) | s[:,2]
        t = (r,)+tuple(map(int,s[int(np.argmin(h))]))
        if best is None or t<best: best=t
    return best

start = (15,240,3840,61440)
seen={start}
reps=[start]
rows={}
for p in reps:
    row={}
    block=[next(k for k,m in enumerate(p) if m>>i&1) for i in range(16)]
    for i,j in combinations(range(16),2):
        s=list(p)
        d=(1<<i)|(1<<j)
        s[block[i]]^=d
        s[block[j]]^=d
        q=canon(tuple(sorted(s)))
        row[q]=row.get(q,0)+1
        if q not in seen:
            seen.add(q)
            reps.append(q)
    rows[p]=row
reps.sort()
Q=sp.Matrix([[rows[p].get(q,0) for q in reps] for p in reps])
N=len(reps)
assert N==34 and Q*sp.ones(N,1)==120*sp.ones(N,1)
x=sp.Symbol("x")
roots=sp.polys.polytools.ground_roots(Q.charpoly(x).as_expr(),x)
assert sum(roots.values())==N
# Left spectral projectors, with denominators suppressed. Reversibility
# makes a zero diagonal equivalent to the entire row being zero.
eye=sp.eye(N)
spectra=[[] for p in reps]
for r in roots:
    P=eye
    for s in roots:
        if s!=r: P=P*(Q-s*eye)
    for i in range(N):
        if P[i,i]: spectra[i].append(int(r))
        else: assert P.row(i)==sp.zeros(1,N)
forced=[i for i in range(N) if 0 not in spectra[i]]
i=min(forced,key=lambda i:(len(spectra[i]),reps[i]))
ev=sorted(spectra[i])
y=eye.row(i)
for s in ev: y=y*(Q-s*eye)
assert y==sp.zeros(1,N)
print("exact affine quotient spectrum (eigenvalue,multiplicity):",sorted(roots.items()))
print("forced orbit count:",len(forced),"of",N)
print("shortest row annihilator: mask tuple, distinct roots, constant coefficient:",
      tuple(f"{m:04x}" for m in reps[i]),ev,prod(-s for s in ev))
print("If Qz=(24^5/2)1, this coordinate must equal",sp.Rational(24**5,2*120))
# Stream of weights in lexicographic orbit order, with no masks required.
w="0000112213132332"
p=tuple(sorted(sum(1<<j for j,c in enumerate(w) if c==str(k)) for k in range(4)))
t=reps.index(canon(p))
v,params=Q.T.gauss_jordan_solve(eye[:,t])
v=v.subs({s:0 for s in params})
den=sp.ilcm(*(a.q for a in v))
mod=1
while den%(5*mod)==0: mod*=5
h=[int(den*a)%mod for a in v]
assert not any(int(a)%mod for a in (sp.Matrix(h).T*Q))
print("lexicographic modular certificate: modulus, weights, RHS residue:",
      mod,h,(sum(h)*24**5//2)%mod)
```
