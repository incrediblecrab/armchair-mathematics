```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from itertools import permutations, combinations
from collections import Counter
from fractions import Fraction

# A continuous interior search on KG(9,2). Fix all nine weighted point
# degrees equal to 2. Explore every segment between two spanning covers
# by doubled edges and odd cycles, up to simultaneous ground-point relabeling.
E = list(combinations(range(9), 2))
idx = np.zeros((9, 9), dtype=int)
for j, (u, v) in enumerate(E):
    idx[u,v] = idx[v,u] = j
H0 = np.array([[int(bool(set(e) & set(f))) for f in E] for e in E])
perms = np.array(list(permutations(range(9))), dtype=np.int8)
types = [(2,2,2,3), (2,2,5), (2,7), (3,3,3), (9,)]
reps, orbits, stabilizers = [], [], []

def decode(mask):
    return [i for i in range(36) if (mask >> i) & 1]

def masks(p, groups):
    ans = []
    for group in groups:
        a = np.zeros(len(p), dtype=np.int64)
        for j in group:
            u, v = E[j]
            a |= np.left_shift(np.int64(1), idx[p[:,u], p[:,v]])
        ans.append(a)
    return ans

for parts in types:
    groups = [[], []]  # weights 1 and 2
    i = 0
    for k in parts:
        if k == 2:
            groups[1].append(idx[i,i+1])
        else:
            groups[0].extend(idx[i+j, i+(j+1)%k] for j in range(k))
        i += k
    m, d = masks(perms, groups)
    rep = tuple(sum(1 << int(j) for j in g) for g in groups)
    reps.append(rep)
    stabilizers.append(perms[(m == rep[0]) & (d == rep[1])])
    orbits.append(set(zip(map(int,m), map(int,d))))
print("cover counts:", [len(o) for o in orbits], flush=True)

S = 256
stats = Counter()
unresolved = []
worst = (0., None)

def weight(key):
    m, d = key
    return np.array([((m >> j) & 1) + 2*((d >> j) & 1) for j in range(36)])

def certify(x0, y0, keypair):
    global worst
    keep = (x0+y0)>0
    x, y = x0[keep], y0[keep]
    H = H0[np.ix_(keep,keep)]
    # At normalized coordinates n=9, h=36-||w||^2. The incidence
    # witness works on the whole segment if it works at both endpoints.
    if 4*max(x@x,y@y) <= 45:
        stats["incidence segments"] += 1
        return
    def visit(l, r, depth):
        global worst
        q = 1 << depth
        t = (l+r)/(2*q)
        w = (1-t)*x + t*y
        u = np.sqrt(w)
        vals, V = np.linalg.eigh(H * np.outer(u,u))
        rat = float(np.minimum(vals,0) @ np.minimum(vals,0))/(15.75-w@w)
        if rat > worst[0]:
            worst = (rat, (keypair, str(Fraction(l+r,2*q))))
        # This approximate positive part gives only the trial. Everything
        # below tests integer coefficients for a rational PSD certificate.
        F = np.rint(S*(V*np.sqrt(np.maximum(vals,0)))/u[:,None]).astype(np.int64)
        R = S**2*H - F@F.T
        assert int(abs(R).max()) < 4*S**2
        Q = S**4*(12*H-3) - 16*R**2
        a, b, c = int(x@Q@x), int(x@Q@y), int(y@Q@y)
        def bil(i,j):
            return a*(q-i)*(q-j) + b*((q-i)*j+i*(q-j)) + c*i*j
        if min(bil(l,l), bil(l,r), bil(r,r)) >= 0:
            stats["PSD-certified intervals"] += 1
            stats["greatest subdivision depth"] = max(stats["greatest subdivision depth"],depth)
            return
        if depth == 12:
            unresolved.append((keypair,l,r,q))
            return
        visit(2*l,l+r,depth+1)
        visit(l+r,2*r,depth+1)
    visit(0,1,0)

for i, rep in enumerate(reps):
    st = stabilizers[i]
    x = weight(rep)
    for j in range(i,len(types)):
        todo = orbits[j].copy()
        covered = 0
        while todo:
            key = todo.pop()
            m, d = masks(st, [decode(z) for z in key])
            orbit = set(zip(map(int,m),map(int,d)))
            todo.difference_update(orbit)
            covered += len(orbit)
            stats["representative segments"] += 1
            certify(x,weight(key),(rep,key))
        assert covered == len(orbits[j])
    print("finished first type", types[i], dict(stats), flush=True)

N = sum(map(len,orbits))
print("labeled unordered segments including singletons:", N*(N+1)//2)
print("uncertified intervals:",len(unresolved),unresolved[:3])
print("largest numerical ratio among PSD trial midpoints:",worst)
```
