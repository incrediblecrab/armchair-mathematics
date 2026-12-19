```python
from itertools import product
from pathlib import Path
from time import monotonic
from math import gcd
import subprocess
import numpy as np
import zlib, base64
from sympy import ZZ, factorint
from sympy.polys.galoistools import gf_irreducible_p

start = monotonic()

# Construct a small coset representation of J1 for a complete marks sweep.
# Work with Janko's two 7-dimensional matrices over F_11.
E = np.eye(7, dtype=np.int16)
X = np.roll(E, 1, axis=1)
v = np.array([-3,2,-1,-1,-3,-1,-3], dtype=np.int16)
Y = np.stack([s*np.roll(v,-i) for i,s in enumerate([1,-1,1,1,1,-1,-1])]) % 11
assert np.array_equal((Y @ Y.T) % 11, E)

def closure(gens, cap):
    key = lambda a: a.astype(np.uint8, copy=False).tobytes()
    seen = {key(E): 0}
    layers = []
    layer = E[None,:,:]
    while len(layer):
        layers.append(layer)
        new = []
        for g in gens:
            for a in ((layer @ g) % 11).astype(np.uint8):
                k = a.tobytes()
                if k not in seen:
                    seen[k] = len(seen)
                    if len(seen) > cap:
                        return None, None
                    new.append(a)
        layer = np.array(new, dtype=np.int16)
    return np.concatenate(layers), seen

A, idx = closure([X,Y], 175560)
assert A is not None and len(A) == 175560
assert all(idx[A[i].astype(np.uint8).tobytes()] == i for i in (0,1,17,100,175559))
def power(a, e):
    b = E
    while e:
        if e & 1:
            b = (b @ a) % 11
        a = (a @ a) % 11
        e //= 2
    return b

involutions = np.flatnonzero((((A @ A) % 11) == E).all(axis=(1,2)))[1:]
assert len(involutions) == 1463
u = next(x for x in A[1:] if np.array_equal(power(x,11), E))
uv = (u @ A[involutions]) % 11
candidates = involutions[((((uv @ uv) % 11 @ uv) % 11) == E).all(axis=(1,2))]
for j in candidates:
    H, _ = closure([u,A[j]], 660)
    if H is not None and len(H) == 660:
        break
else:
    raise ArithmeticError("no subgroup of index 266 found")
def ids(mats):
    return [idx[a.tobytes()] for a in mats.astype(np.uint8)]
labels = np.full(len(A), -1, dtype=int)
reps = []
for k in range(len(A)):
    if labels[k] >= 0:
        continue
    coset = ids((H @ A[k]) % 11)
    assert np.all(labels[coset] == -1)
    labels[coset] = len(reps)
    reps.append(k)
assert len(reps) == 266
gs = [labels[ids((A[reps] @ s) % 11)] for s in (X,Y)]
assert all(sorted(g) == list(range(266)) for g in gs)
from sympy.combinatorics import Permutation, PermutationGroup
assert PermutationGroup([Permutation(g.tolist()) for g in gs]).order() == len(A)
packed = np.array(gs, dtype="<u2").tobytes()
print("J1 verified degree-266 generators (base85 of zlib of 2x266 little-endian uint16):",
      base64.b85encode(zlib.compress(packed,9)).decode(), flush=True)
del A, idx, uv, labels, H

# Fill the gaps in the prime-power PSL(2,q) range, starting with all
# remaining cases below |J1|. The previous binary constructs full tables.
def psl2(q):
    ((p,e),) = factorint(q).items()
    if e == 1:
        add = [[(i+j)%p for j in range(p)] for i in range(p)]
        mul = [[(i*j)%p for j in range(p)] for i in range(p)]
    else:
        f = next((1,)+cs for cs in product(range(p),repeat=e)
                 if cs[-1] and gf_irreducible_p([1,*cs],p,ZZ))
        mod = list(reversed(f))[:e]
        vec = [[i//p**j%p for j in range(e)] for i in range(q)]
        def pack(w):
            return sum((c%p)*p**j for j,c in enumerate(w[:e]))
        def times(x,y):
            w = [0]*(2*e-1)
            for i,a in enumerate(x):
                for j,b in enumerate(y):
                    w[i+j] += a*b
            for i in range(2*e-2,e-1,-1):
                for j,c in enumerate(mod):
                    w[i-e+j] -= w[i]*c
            return pack(w)
        add = [[pack([a+b for a,b in zip(x,y)]) for y in vec] for x in vec]
        mul = [[times(x,y) for y in vec] for x in vec]
    neg = [a.index(0) for a in add]
    inv = [None]+[a.index(1) for a in mul[1:]]
    def primitive(a):
        s,b = set(),1
        while b not in s:
            s.add(b)
            b = mul[a][b]
        return len(s)==q-1
    t = next(a for a in range(1,q) if primitive(a))
    return q*(q*q-1)//gcd(2,q-1), [
        [add[i][1] for i in range(q)] + [q],
        [q]+[neg[inv[i]] for i in range(1,q)]+[0],
        mul[mul[t][t]] + [q],
    ]

exe = Path.cwd()/"marks-sweep-80e4j97k"/"sweep"
print("Previous complete-table executable retained:", exe.is_file(), flush=True)
if exe.is_file():
    for q in (32,37,41,43,47,49,53,59,61,67,71,73,79,81,83,89,64):
        if monotonic()-start >= 275:
            break
        n, gs = psl2(q)
        data = f"{n} {q+1} {len(gs)}\n"+"\n".join(" ".join(map(str,g)) for g in gs)
        try:
            r = subprocess.run([str(exe)],input=data,text=True,capture_output=True,
                               timeout=min(52,max(1,280-(monotonic()-start))))
        except subprocess.TimeoutExpired:
            print("PSL2", q, "INCOMPLETE: timeout", flush=True)
            continue
        if r.returncode:
            print("PSL2", q, "INCOMPLETE", r.returncode, r.stderr[:300], flush=True)
            continue
        rows = r.stdout.splitlines()
        assert rows and "unrestricted="+str(n) in rows[0]
        print("PSL2", q, rows[0], rows[1], flush=True)
        for row in rows[2:]:
            if "gap=-" in row or "gap=0 " in row:
                print(row, flush=True)
```
