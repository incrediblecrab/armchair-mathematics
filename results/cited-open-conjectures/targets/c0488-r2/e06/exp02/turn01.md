```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
import numpy as np

F = range(3)
P = [(0,)*j + (1,) + t for j in range(5) for t in product(F, repeat=4-j)]
ix = {p:i for i,p in enumerate(P)}
def norm(p):
    a = next(x for x in p if x)
    return tuple(a*x % 3 for x in p)
B = [i for i,(h,a,b,c,d) in enumerate(P)
     if h == 0 and (a*a+b*b+c*c+2*d*d) % 3 == 0]
fixed = tuple(i for i,(h,a,b,c,d) in enumerate(P) if h and c == d == 0)
omega = sorted((t for t in product(range(4), repeat=5)
                if sum(t) == 3 and 3 not in t[1:4]), reverse=True)
print("r, omega', H':", [(r, omega[r-4], sum(x*w for x,w in zip(omega[r-4], (27,9,3,1))))
                          for r in (10,11)])

dirs = set()
for p,q in combinations(P[81:], 2):
    dirs.add(frozenset(tuple((s*x+t*y) % 3 for x,y in zip(p[1:],q[1:]))
                       for s,t in product(F,repeat=2)))
bt = {P[i][1:] for i in B}
external = [D for D in dirs if not D & bt]
planes = []
for D in external:
    remaining = set(range(81))
    while remaining:
        a = P[min(remaining)][1:]
        C = tuple(sorted(ix[(1,)+tuple((x+y)%3 for x,y in zip(a,v))] for v in D))
        planes.append(C)
        remaining.difference_update(C)
assert len(B)==10 and len(dirs)==130 and len(external)==45 and len(set(planes))==405
planes.remove(fixed)
planes.sort()
pi = {C:i for i,C in enumerate(planes)}

# These generators preserve B and the fixed plane, hence cubic ranks,
# rational closures, line containment, and the set of allowable extra rows.
def image(p,g):
    h,*v = p
    if g < 2:
        v[g] = (v[g]+h)%3
    elif g < 6:
        v[g-2] = -v[g-2]%3
    else:
        v[0],v[1] = v[1],v[0]
    return ix[norm((h,*v))]
gens = []
for g in range(7):
    perm = [image(p,g) for p in P]
    assert {perm[i] for i in B} == set(B) and {perm[i] for i in fixed} == set(fixed)
    gens.append([pi[tuple(sorted(perm[i] for i in C))] for C in planes])

lines = set()
for i,j in combinations(range(121),2):
    p,q = P[i],P[j]
    k,l = [ix[norm(tuple((a+t*b)%3 for a,b in zip(p,q)))] for t in (1,2)]
    lines.add((1<<i)|(1<<j)|(1<<k)|(1<<l))
assert len(lines)==1210
lines = tuple(lines)

M = list(combinations_with_replacement(range(5),3))
V = np.array([[p[a]*p[b]*p[c]%3 for a,b,c in M] for p in P], dtype=np.int16)
def echelon(A):
    A = A.copy()
    piv = []
    for c in range(A.shape[1]):
        k = len(piv)
        nz = np.flatnonzero(A[k:,c])
        if not len(nz): continue
        j = k+int(nz[0])
        A[[k,j]] = A[[j,k]]
        A[k] = (A[k]*A[k,c])%3
        v = A[:,c].copy()
        v[k] = 0
        A = (A-v[:,None]*A[k])%3
        piv.append(c)
    return A[:len(piv)], piv

# Extension statistics count (unordered plane pair, extra affine point)
# with the extra point outside the unextended closure.
ranks = Counter()
stats = defaultdict(Counter)
maxima = {}
hits = []
def record(typ, rank, mask, weight, i, j, extra):
    n = mask.bit_count()
    hasline = any(mask & L == L for L in lines)
    key = (typ,rank,hasline)
    stats[key][n] += weight
    if key not in maxima or n > maxima[key][0]:
        maxima[key] = (n,planes[i],planes[j],extra)
    if n >= (38 if rank <= 24 else 40) and not hasline and len(hits)<8:
        hits.append((typ,rank,n,planes[i],planes[j],extra,
                     [t for t in range(121) if mask>>t&1]))

seen = set()
orbits = 0
for i,j in combinations(range(len(planes)),2):
    if (i,j) in seen: continue
    orbit = {(i,j)}
    stack = [(i,j)]
    while stack:
        a,b = stack.pop()
        for perm in gens:
            u,v = perm[a],perm[b]
            pair = (u,v) if u<v else (v,u)
            if pair not in orbit:
                orbit.add(pair)
                stack.append(pair)
    seen.update(orbit)
    w = len(orbit)
    orbits += 1
    seed = sorted(set(B).union(fixed,planes[i],planes[j]))
    R,piv = echelon(V[seed])
    rank = len(piv)
    ranks[rank] += w
    if rank > 25: continue
    free = [t for t in range(35) if t not in piv]
    Q = (V[:,free] - V[:,piv] @ R[:,free])%3
    zero = ~Q.any(axis=1)
    assert zero[seed].all()
    base = sum(1<<int(t) for t in np.flatnonzero(zero))
    record("base",rank,base,w,i,j,None)
    if rank == 25: continue
    # In the quotient by the seed span, one added row captures exactly
    # the projective fiber of its nonzero residue, including infinity rows.
    fibers = defaultdict(list)
    for t in np.flatnonzero(~zero):
        q = Q[t]
        fibers[((q*q[np.flatnonzero(q)[0]])%3).tobytes()].append(int(t))
    for ids in fibers.values():
        affine = [t for t in ids if t<81]
        if affine:
            mask = base | sum(1<<t for t in ids)
            record("extra",rank+1,mask,w*len(affine),i,j,affine[0])

assert sum(ranks.values()) == len(seen) == 404*403//2
print("external directions, eligible planes including fixed, plane pairs, orbits:",
      len(external),len(planes)+1,len(seen),orbits)
print("seed rank histogram:", sorted(ranks.items()))
print("type, rank, contains full line, weighted cases, largest rational closure, passing cases")
for key,hist in sorted(stats.items()):
    threshold = 38 if key[1]<=24 else 40
    print(*key, sum(hist.values()), max(hist), sum(w for n,w in hist.items() if n>=threshold))
print("largest line-free witnesses (plane and extra IDs, affine ID = base-3 z1z2z3z4):")
for key,val in sorted(maxima.items()):
    if not key[2]: print(key,val)
print("line-free threshold witnesses:",hits)
```
