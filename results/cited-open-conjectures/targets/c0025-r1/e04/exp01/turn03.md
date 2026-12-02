```python
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import numpy as np

work = Path("tits_marks_7a_72ivj")
H = np.load(work/"point_stabilizer.npy", mmap_mode="r")
T = np.load(work/"point_transversal.npy", mmap_mode="r")
lines = np.load(work/"gens.npz")["lines"]
n = T.shape[0]
one = np.arange(n, dtype=np.uint16)
size = n*len(H)
assert (n, size) == (1755, 17971200)
Ti = np.argsort(T, axis=1).astype(np.uint16)

# A base makes t*x = y*t decidable from the images of just these points.
base = [0]
J = np.arange(len(H))
while len(J) > 1:
    fixed = np.count_nonzero(H[J] == one, axis=0)
    b = int(fixed.argmin())
    assert fixed[b] < len(J)
    base.append(b)
    J = J[H[J,b] == b]
print("base", base, flush=True)

def transport(x, y, first=False):
    # Every candidate conjugator is uniquely t=T[i]*H[j].
    hj = H[:,int(x[0])]
    buckets = {int(v):np.flatnonzero(hj == v) for v in np.unique(hj)}
    needed = Ti[one, y]
    total = 0
    for i in np.flatnonzero(np.isin(needed, list(buckets))):
        js = buckets[int(needed[i])]
        for b in base[1:]:
            a = T[i, H[js, x[b]]]
            c = y[T[i, H[js, b]]]
            js = js[a == c]
            if not len(js):
                break
        if first and len(js):
            return True
        total += len(js)
    return total

def power(x, k):
    r = one
    while k:
        if k & 1:
            r = x[r]
        x = x[x]
        k >>= 1
    return r

def signature(x):
    p = x.tolist()
    seen = bytearray(n)
    counts = Counter()
    for i in range(n):
        if not seen[i]:
            j = i
            k = 0
            while not seen[j]:
                seen[j] = 1
                j = p[j]
                k += 1
            counts[k] += 1
    return tuple(sorted(counts.items()))

def fixed_lines(x):
    return int(np.count_nonzero(np.all(np.sort(x[lines],axis=1)==lines,axis=1)))

records = []
sig_index = {}
covered = 0
def insert(x):
    global covered
    sig = signature(x)
    order = lcm(*(k for k,_ in sig))
    for j in sig_index.get(sig, ()):
        if any(transport(u, x, first=True) for u in records[j]["test"]):
            return
    if order == 1:
        cen = norm = size
        test = [one]
        phi = 1
    else:
        units = [e for e in range(1,order) if gcd(e,order)==1]
        cen = transport(x,x)
        assert cen > 0 and size % cen == 0
        # A nonempty transporter to x^e is one coset of C_G(x).
        aut = [1] + [e for e in units[1:] if transport(x,power(x,e),first=True)]
        norm = cen*len(aut)
        phi = len(units)
        assert size % norm == 0 and phi % len(aut) == 0
        remaining = set(units)
        test = []
        while remaining:
            e = min(remaining)
            test.append(power(x,e))
            remaining.difference_update((a*e)%order for a in aut)
        assert len(test)*len(aut) == phi
    mass = (size//norm)*phi
    row = dict(x=x.copy(), test=test, order=order, cen=cen, norm=norm, mass=mass,
               points=int(np.count_nonzero(x==one)), lines=fixed_lines(x))
    sig_index.setdefault(sig,[]).append(len(records))
    records.append(row)
    covered += mass
    assert covered <= size

rng = np.random.default_rng(22403)
insert(one)
for attempt in range(4000):
    h = H[int(rng.integers(len(H)))]
    x = h if attempt%4 == 0 else T[int(rng.integers(n))][h]
    m = lcm(*(k for k,_ in signature(x)))
    for k in range(1,m):
        if m%k == 0:
            insert(power(x,k))
    if covered == size:
        break
print("covered",covered,"of",size,"after",attempt+1,"draws",flush=True)
assert covered == size

records.sort(key=lambda r:(r["order"],r["cen"],r["points"],r["lines"]))
np.savez(work/"cyclic.npz", reps=np.array([r["x"] for r in records]),
         rows=np.array([[r[k] for k in ("order","cen","norm","mass","points","lines")]
                        for r in records],dtype=np.int64))
print("cyclic rows: id order centralizer normalizer generator-count fixed-points fixed-lines")
for j,r in enumerate(records):
    print(j, *(r[k] for k in ("order","cen","norm","mass","points","lines")))
for key,degree,want in [("points",1755,7424000),("lines",2925,4921344)]:
    z = [j for j,r in enumerate(records) if r[key]==0]
    D = sum(records[j]["mass"] for j in z)
    assert D==want and sum(r["mass"]*r[key] for r in records)==size
    print("degree",degree,"zero rows",z,"D",D,"delta",Fraction(D,size),
          "325D-89|G|",325*D-89*size)
```
