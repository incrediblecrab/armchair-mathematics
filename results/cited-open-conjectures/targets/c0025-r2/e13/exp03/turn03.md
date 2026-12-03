```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce, lru_cache
from importlib.metadata import distributions
from math import gcd, prod
from pathlib import Path
import numpy as np
from sympy import Matrix

print("Installed algebra packages:", sorted(
    n for p in distributions() if (n := p.metadata.get("Name")) and
    any(s in n.lower() for s in ("libgap", "sagemath", "ctbllib", "chevie", "gappy", "oscar"))))
for base in map(Path, ("/usr/share", "/usr/local/share", "/opt/homebrew/share",
                      "/var/cache/apt/archives", "/opt/gap", "/opt/sagemath/local/share")):
    for pat in ("gap*/pkg/[Cc][Tt][Bb]*/tbl", "gap*/pkg/ctbllib*/data",
                "gap-character-tables*.deb", "pkg/ctbllib*/tbl"):
        for p in base.glob(pat):
            print("Offline character-table resource:", p)

G = 76532479683774853939200
H = 3311126603366400
I = np.eye(6, dtype=np.int64)
A = 2*I.copy()
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)
highest = np.array([1,2,3,2,1,2])
theta = highest @ A
z = np.array([1,2,0,1,2,0])
assert np.all((A @ z) % 3 == 0)
graph = [4,3,2,1,0,5]
blocks = [(0,4),(1,3),(2,),(5,)]
U = np.array([[int(i in b) for b in blocks] for i in range(6)])
SF = []
for b in blocks:
    s = reduce(np.matmul, (S[i] for i in b), I)
    r = (s @ U)[[v[0] for v in blocks],:]
    assert np.array_equal(s @ U, U @ r)
    SF.append(r)

def row_orbit(v):
    seen = {tuple(v)}
    todo = [v]
    for x in todo:
        for s in S:
            y = x @ s
            if tuple(y) not in seen:
                seen.add(tuple(y))
                todo.append(y)
    return np.array(todo)

roots = row_orbit(A[0])
froots = np.unique(roots @ U, axis=0)
assert len(roots) == 72 and len(froots) == 48
assert tuple(theta) in set(map(tuple,roots))

def weyl_classes(gens, size):
    gens = [s.astype(np.int16) for s in gens]
    todo = [np.eye(len(gens[0]),dtype=np.int16)]
    unseen = {todo[0].tobytes()}
    for w in todo:
        for s in gens:
            x = w @ s
            k = x.tobytes()
            if k not in unseen:
                unseen.add(k)
                todo.append(x)
    assert len(unseen) == size
    for w in todo:
        if w.tobytes() not in unseen:
            continue
        unseen.remove(w.tobytes())
        cl = [w]
        for x in cl:
            for s in gens:
                y = s @ x @ s
                k = y.tobytes()
                if k in unseen:
                    unseen.remove(k)
                    cl.append(y)
        yield w.astype(np.int64), len(cl)

def torus(m):
    m = Matrix(m)
    d = abs(int(m.det()))
    gens = np.array((d*m.inv()).tolist(), dtype=np.int64).T
    pts = [np.zeros(m.rows,dtype=np.int64)]
    seen = {tuple(pts[0])}
    for v in pts:
        for u in gens:
            x = (v+u) % d
            if tuple(x) not in seen:
                seen.add(tuple(x))
                pts.append(x)
    assert len(pts) == d
    return d,pts

def reduced(v,d):
    e = reduce(gcd,map(int,v),int(d))
    return (int(d)//e,tuple(int(x)//e for x in v))

@lru_cache(None)
def alcove(d, vt):
    # W_aff = Q^vee semidirect W. Its CLOSED fundamental alcove
    # contains exactly one point of every orbit, including on its walls.
    v = np.array(vt,dtype=np.int64) % d
    for _ in range(500):
        y = A @ v
        neg = np.flatnonzero(y < 0)
        if len(neg):
            i = neg[0]
            v[i] -= y[i]
        else:
            over = int(theta @ v)-d
            if over <= 0:
                return reduced(v,d)
            v -= over*highest
    raise ArithmeticError("alcove reduction failed")

def rawkey(v,d):
    return alcove(*reduced(v%d,d))

@lru_cache(None)
def project(raw):
    d,vt = raw
    v = np.array(vt)
    return min(rawkey(3*v+j*d*z,3*d) for j in range(3))

@lru_cache(None)
def graph_image(k):
    d,vt = k
    return project(rawkey(np.array(vt)[graph],d))

def projective_order(k):
    d,vt = k
    # The simple roots generate the character lattice of the adjoint torus.
    return reduced(A @ np.array(vt),d)[0]

def collect(gens,W,sub):
    rawmass = defaultdict(Fraction)
    rc = {}
    eye = np.eye(len(gens[0]),dtype=np.int64)
    for w,n in weyl_classes(gens,W):
        # The graph automorphism is -w0 on the E6 cocharacter lattice.
        d,pts = torus(2*w-eye if sub else 2*w+eye)
        counts = Counter()
        for p in pts:
            v = U @ p if sub else p
            k = rawkey(v,d)
            r = int(np.count_nonzero(((froots if sub else roots) @ p) % d == 0))
            assert rc.setdefault(k,r) == r
            counts[k] += 1
        for k,c in counts.items():
            rawmass[k] += Fraction(n*c,W*d)
    assert sum(rawmass.values()) == 1
    return rawmass,rc

hm,hr = collect(SF,1152,True)
gm,gr = collect(S,51840,False)
print("Simply connected semisimple classes, H and Gtilde:",len(hm),len(gm),flush=True)
assert len(hm) == 16 and len(gm) == 64
mass = defaultdict(Fraction)
rG = {}
for k,b in gm.items():
    p = project(k)
    mass[p] += b
    assert rG.setdefault(p,gr[k]) == gr[k]
hits = {project(k) for k in hm}
assert hits <= mass.keys()
stable = {p for p in mass if graph_image(p) == p}
print("Odd classes, F4-fusion hits, graph-stable classes:",len(mass),len(hits),len(stable))
print("Stable but not hit:",stable-hits,"; hit but not stable:",hits-stable)
assert hits <= stable
# Each fusion hit supplies x=g^((m+1)/2)t. Conversely any such outer
# square centralizes its m-th power and so lies in a graph-stable class.
if hits == stable:
    print("Odd-order outer-square mask squeezed exactly between identical sets.")

oddmiss = Fraction()
fibre_miss = Fraction()
print("order, G roots, |C_G(s)|, H roots/|C_H(h)| for lifts from H, fibre mass")
for p,b in sorted(mass.items(),key=lambda kv:(projective_order(kv[0]),rG[kv[0]],kv[0])):
    r = rG[p]
    # Rational tori containing a fixed s and unipotents commuting with s
    # are equinumerous upstairs; both numbers are 2^(#centralizing roots).
    c = 2**r / b
    assert c.denominator == 1 and G % int(c) == 0
    pH = [(hr[h],2**hr[h]/hm[h]) for h in hm if project(h)==p]
    assert all(v.denominator == 1 and H%int(v)==0 for _,v in pH)
    print(projective_order(p),r,int(c),[(r0,int(c0)) for r0,c0 in pH],b)
    if not pH:
        fibre_miss += b
        oddmiss += b / 2**r
print("Exact odd-order D:",G*oddmiss,"; odd miss proportion in G:",oddmiss)
print("All-order D lower bound from missing odd parts:",G*fibre_miss,
      "; proportion:",fibre_miss,
      "; 325D-89|G| lower bound:",G*(325*fibre_miss-89),flush=True)
```
