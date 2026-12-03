```python
import itertools as it
import math
from collections import defaultdict, Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

def fw(a):
    a = a.copy()
    k = 1
    while k < a.shape[-1]:
        v = a.reshape(-1, 2*k)
        l, r = v[:, :k].copy(), v[:, k:].copy()
        v[:, :k], v[:, k:] = l+r, l-r
        k *= 2
    return a

masks = np.arange(65536)
bits = np.arange(16)
W = fw(1-2*((masks[:,None]>>bits)&1))
valid = np.flatnonzero(W[:,15]==0)
top = [7,11,13,14]
groups = defaultdict(list)
for h in valid:
    groups[tuple(W[h,top])].append(h)

# Quotient the first slice by input translations, permutations, and output
# negation. Each of these operations extends to the entire odd lift.
perm = []
for pi in it.permutations(range(4)):
    xs = np.array([sum(((x>>i)&1)<<pi[i] for i in range(4)) for x in range(16)])
    perm.extend(xs ^ a for a in range(16))
perm = np.array(perm)
seen = set()
reps = []
for h in valid:
    if h not in seen:
        orbit = (((h>>perm)&1) @ (1<<bits))
        seen.update(orbit.tolist())
        seen.update((65535^orbit).tolist())
        reps.append(h)

lift = [s if s.bit_count()%2 else s+32 for s in range(32)]
def signature(w):
    ids = sorted(range(6),key=lambda i:-abs(int(w[1<<i])))
    ids = [i for i in ids if w[1<<i]]
    b = tuple(abs(int(w[1<<i])) for i in ids)
    rows = {sum(((s>>i)&1)<<j for j,i in enumerate(ids)) for s in np.flatnonzero(w)}
    return b, tuple(sorted(s for s in rows if not any(s!=t and s&t==s for t in rows)))

witness = {}
pairs = 0
for h in reps:
    for j in groups[tuple(W[h,top])]:
        w = np.zeros(64,dtype=int)
        w[lift] = np.r_[W[h]+W[j],W[h]-W[j]]
        sig = signature(w)
        witness.setdefault(sig,(int(h),int(j)))
        pairs += 1
print("Slice reps, representative pairs, total signatures:",len(reps),pairs,len(witness))

def assess(b,rows):
    M = np.array([[(s>>i)&1 for i in range(len(b))] for s in rows])
    B = np.array(b)/32
    sol = minimize(lambda x:-B@x, np.full(len(b),1/math.sqrt(len(b))),jac=lambda x:-B,
        bounds=[(0,1)]*len(b), constraints=[dict(type='ineq',fun=lambda x:1-M@(x*x),
        jac=lambda x:-2*M*x)],method='SLSQP',options={'ftol':1e-12,'maxiter':200})
    x = sol.x/math.sqrt(max(1,max(M@(sol.x**2))))
    # Exact upper certificate: for a multiset of T support rows, with
    # incidence counts c_i, Cauchy gives objective² ≤ T Σ (b_i/32)²/c_i.
    counts = M.sum(axis=0).copy()
    T = len(rows)
    for k in range(3000):
        if T*np.sum((B**2)/counts) < 1-1e-10:
            upper = T*sum(Fraction(int(a)**2,1024*int(c)) for a,c in zip(b,counts))
            if upper < 1:
                return float(B@x), True, tuple(x.round(6))
        counts += M[np.argmax(M @ ((B/counts)**2))]
        T += 1
    return float(B@x), False, tuple(x.round(6))

best = {}
unresolved = []
for (b,rows),pair in witness.items():
    if sum(b)<=32:
        continue
    score, certified, x = assess(b,rows)
    if not certified:
        unresolved.append((score,b,rows,pair,x))
    k = len(b)
    if k not in best or score>best[k][0]:
        best[k] = (score,b,rows,pair,x)
print("Best among singleton L1 > 1, by number of active singletons:")
for k in sorted(best): print(k,best[k])
print("Signatures without an exact upper certificate or trivial L1 bound:",len(unresolved))
for r in sorted(unresolved,reverse=True)[:8]: print(r)
```
