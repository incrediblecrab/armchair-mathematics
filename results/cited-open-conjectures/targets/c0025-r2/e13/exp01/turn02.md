```python
import itertools
from collections import deque
from pathlib import Path
import tempfile
import numpy as np

def orbit(gens, start):
    seen = {start}
    q = deque([start])
    while q:
        i = q.popleft()
        for g in gens:
            j = int(g[i])
            if j not in seen:
                seen.add(j)
                q.append(j)
    return sorted(seen)

def setorbit(gens, start, cap):
    sets = [np.array(sorted(start), dtype=np.int16)]
    ids = {sets[0].tobytes(): 0}
    perms = []
    for s in sets:
        row = []
        for g in gens:
            t = np.sort(g[s]).astype(np.int16, copy=False)
            k = t.tobytes()
            if k not in ids:
                ids[k] = len(sets)
                sets.append(t)
                if len(sets) > cap:
                    raise ValueError(f"set orbit exceeded {cap}")
            row.append(ids[k])
        perms.append(row)
    return np.array(sets), np.array(perms, dtype=np.int16).T.copy()

# E7 Gram matrix; the seven simple root reflections generate W(E7).
B = 2*np.eye(7, dtype=int)
for i,j in [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)]:
    B[i,j] = B[j,i] = -1
V = np.array([v for v in itertools.product(range(3), repeat=7)
              if next((a for a in v if a), 0) == 1], dtype=int)
V = V[np.sum((V @ B)*V, axis=1) % 3 == 2]
lookup = {tuple(v):i for i,v in enumerate(V)}
assert len(V) == 351
def refl(r):
    U = (V - ((V@B@r)[:,None])*r) % 3
    U = (U*U[np.arange(len(U)), (U!=0).argmax(axis=1), None]) % 3
    return np.array([lookup[tuple(u)] for u in U], dtype=np.int16)
basis = np.eye(7, dtype=int)
w = [refl(e) for e in basis]
roots = orbit(w, lookup[tuple(basis[0])])
assert len(roots) == 63
outside = next(i for i in range(351) if i not in roots)
h = w + [refl(V[outside])]
systems, act = setorbit(h, roots, 3159)
print("lines, E7 systems:", len(V),len(systems),flush=True)
assert len(systems) == 3159

# A Fischer transposition x corresponding to E7 system 0 centralizes W(E7).
# For a root reflection t not commuting with x the braid relation forces
# x to interchange the point t with the point x^t.
P = np.concatenate((np.array(h), 351+act),axis=1)
ix = {s.tobytes():i+351 for i,s in enumerate(systems)}
x = np.full(3510,-1,dtype=np.int16)
x[351] = 351
for i in range(351):
    if i in roots:
        x[i] = i
    else:
        j = ix[np.sort(refl(V[i])[roots]).tobytes()]
        assert x[j] == -1
        x[i],x[j] = j,i
free = set(np.flatnonzero(x < 0))
W = P[:7].tolist()
obs = []
while free:
    o = orbit(W,min(free))
    assert set(o) <= free
    free.difference_update(o)
    obs.append(o)
print("unassigned W-orbits:",list(map(len,obs)),flush=True)

# Enumerate W-equivariant maps of the remaining orbits, with no guesses
# about which E7 systems x interchanges.
def maps(o, t):
    ix_o = {v:i for i,v in enumerate(o)}
    arr = np.array([[ix_o[g[v]] for g in W] for v in o])
    n = len(o)
    A = np.empty((n,n),dtype=np.int16)
    A[0] = t
    seen = {0}
    q = deque([0])
    good = np.ones(n,dtype=bool)
    while q:
        r = q.popleft()
        for k,s in enumerate(arr[r]):
            b = P[k,A[r]]
            if s not in seen:
                A[s] = b
                seen.add(s)
                q.append(s)
            else:
                good &= (A[s] == b)
        if not good.any():
            return []
    return [A[:,i].copy() for i in np.flatnonzero(good)]

options = [[m for t in obs if len(t)==len(o) for m in maps(o,t)] for o in obs]
print("equivariant choices:",list(map(len,options)),flush=True)
ids = np.arange(3510)
found = 0
for choice in itertools.product(*options):
    for o,m in zip(obs,choice):
        x[o] = m
    if not np.array_equal(x[x],ids) or np.count_nonzero(x==ids)!=694:
        continue
    t = P[7]
    if not np.array_equal(x[t[x]],t[x[t]]):
        continue
    found += 1
    print("involution satisfying fixed-point and braid checks:",found,flush=True)
    gens = np.vstack((P,x))
    cosets, actions = setorbit(gens,range(351),14080)
    print("orbit of the 351-line subset:",len(cosets),flush=True)
    if len(cosets)!=14080:
        continue
    rest = set(range(14080))
    subs = []
    while rest:
        sub = orbit(actions[:8],min(rest))
        rest.difference_update(sub)
        subs.append(len(sub))
    print("H-subdegrees:",subs,flush=True)
    file = tempfile.NamedTemporaryFile(prefix="fi22_exact_", suffix=".npz",
                                      dir=Path.cwd(), delete=False)
    with file:
        np.savez_compressed(file, P=gens, Q=actions, V=V, B=B, systems=systems,
                            roots=roots, outside=outside)
    print("saved generators on 3510 and 14080 points:",Path(file.name).name,flush=True)
print("solutions:",found)
```
