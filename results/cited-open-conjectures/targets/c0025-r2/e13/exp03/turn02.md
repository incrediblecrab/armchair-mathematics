```python
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd, prod
from pathlib import Path
import sys
import numpy as np
from sympy import Matrix

# Check only standard package locations for an offline copy of CTblLib.
for base in {Path.cwd(), Path(sys.prefix), Path("/usr"), Path("/usr/local"),
             Path("/opt/homebrew")}:
    for pat in ("ctbllib*/tbl", "share/gap/pkg/[Cc][Tt][Bb]*/tbl",
                "lib/gap/pkg/[Cc][Tt][Bb]*/tbl",
                "share/julia/artifacts/*/share/gap/pkg/[Cc][Tt][Bb]*/tbl"):
        for p in base.glob(pat):
            print("Offline character-table directory:", p, flush=True)

# Work in the simply connected E6 coroot lattice. The central C3 is
# accounted for before deciding whether a semisimple class can hit H.
I = np.eye(6, dtype=np.int64)
A = 2*I.copy()
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

def orbit_rows(v, gens):
    todo = [tuple(v)]
    seen = set(todo)
    for x in todo:
        for s in gens:
            y = tuple(np.array(x) @ s)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return np.array(todo, dtype=np.int64)

weights = orbit_rows(I[0], S)
roots = orbit_rows(A[0], S)
assert len(weights) == 27 and len(roots) == 72

blocks = [(0,4),(1,3),(2,),(5,)]
U = np.array([[int(i in b) for b in blocks] for i in range(6)], dtype=np.int64)
SF = []
for b in blocks:
    s = reduce(np.matmul, (S[i] for i in b), I)
    r = (s @ U)[[v[0] for v in blocks],:]
    assert np.array_equal(s @ U, U @ r)
    SF.append(r)

def weyl_classes(gens, expected):
    identity = np.eye(len(gens[0]), dtype=np.int16)
    gens = [x.astype(np.int16) for x in gens]
    todo = [identity]
    unseen = {identity.tobytes()}
    for x in todo:
        for s in gens:
            y = x @ s
            k = y.tobytes()
            if k not in unseen:
                unseen.add(k)
                todo.append(y)
    assert len(unseen) == expected
    for x in todo:
        if x.tobytes() not in unseen:
            continue
        unseen.remove(x.tobytes())
        cl = [x]
        for y in cl:
            for s in gens:
                z = s @ y @ s
                k = z.tobytes()
                if k in unseen:
                    unseen.remove(k)
                    cl.append(z)
        yield x.astype(np.int64), len(cl)

def torus(M):
    # A point v/d is fixed exactly when M*v/d is integral.
    m = Matrix(M)
    d = abs(int(m.det()))
    gen = np.array((d*m.inv()).tolist(), dtype=np.int64).T
    zero = (0,)*len(M)
    pts, seen = [zero], {zero}
    for v in pts:
        for u in gen:
            x = tuple((u + v) % d)
            if x not in seen:
                seen.add(x)
                pts.append(x)
    assert len(pts) == d
    return d, np.array(pts, dtype=np.int64)

def spectrum(values, d):
    a = sorted(int(x % d) for x in values)
    k = reduce(gcd, a, d)
    return (d//k, tuple(x//k for x in a))

def keys(v,d):
    e = weights @ v
    raw = spectrum(e,d)
    proj = min(spectrum(3*e + j*d, 3*d) for j in range(3))
    return raw, proj

Fhit = set()
Hraw = set()
for w,n in weyl_classes(SF,1152):
    d,pts = torus(2*w - np.eye(4,dtype=np.int64))
    for p in pts:
        raw,proj = keys(U @ p,d)
        Hraw.add(raw)
        Fhit.add(proj)
print("F4 semisimple spectra (raw, modulo C3):",len(Hraw),len(Fhit),flush=True)

mass = defaultdict(Q)
rootcounts = {}
orders = {}
rawkeys = set()
numtypes = 0
for w,n in weyl_classes(S,51840):
    # Diagram automorphism is -w0, so its Weyl coset is -W.
    d,pts = torus(I + 2*w)
    tally = Counter()
    for v in pts:
        raw,proj = keys(v,d)
        rawkeys.add(raw)
        r = int(np.count_nonzero((roots @ v) % d == 0))
        e = weights @ v
        o = d//reduce(gcd,(int(x) for x in e-e[0]),d)
        assert rootcounts.setdefault(proj,r) == r
        assert orders.setdefault(proj,o) == o
        tally[proj] += 1
    for k,c in tally.items():
        mass[k] += Q(c*n, d*51840)
    numtypes += 1
assert numtypes == 25 and sum(mass.values()) == 1
assert Fhit <= mass.keys()
print("E6 simply connected rational spectra:",len(rawkeys),
      "(64 certifies that spectra distinguish all semisimple classes)")
print("Simple-group spectra, F4 hits:",len(mass),len(Fhit))

# Weight each (rational torus, s in torus) equally at fixed torus type.
# For fixed s this counts |C(s)|_2^2 rational tori, exactly the number
# of unipotents in the connected centralizer in the simply connected group.
# Thus mass includes the even-order elements with that semisimple part.
G = 76532479683774853939200
bound = Q(0)
odd = Q(0)
print("projective order, #centralizing roots, centralizer order in simple G,"
      " Jordan-fibre proportion, semisimple spectrum hit:")
for k in sorted(mass,key=lambda k:(orders[k],rootcounts[k],mass[k],k)):
    b = mass[k]
    r = rootcounts[k]
    c = 2**r / b
    print(orders[k],r,c,b,k in Fhit)
    if k not in Fhit:
        bound += b
        odd += b/2**r
print("All-order derangement lower bound from missed semisimple parts:",bound)
print("Odd-order derangement subtotal from missed spectra:",odd)
print("Certified D lower bound:",G*bound,
      "; lower bound for 325D-89|G|:",G*(325*bound-89),flush=True)
```
