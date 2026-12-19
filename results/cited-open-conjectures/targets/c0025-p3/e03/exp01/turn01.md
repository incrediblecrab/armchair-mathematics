```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm
import numpy as np

N = 17_971_200
target = Fraction(89, 325)

# Enumerate SL(3,3) and its inverse-transpose automorphism coset.
A = np.array(list(product(range(3), repeat=9)), dtype=np.int16).reshape(-1, 3, 3)
cof = np.stack([np.cross(A[:, (i+1)%3], A[:, (i+2)%3]) for i in range(3)], axis=1)
ok = (A[:, 0] * cof[:, 0]).sum(axis=1) % 3 == 1
A, cof = A[ok], cof[ok] % 3
assert 2 * len(A) == N // 1600

def orders3(M):
    I = np.eye(3, dtype=np.int16)
    P = np.broadcast_to(I, M.shape)
    o = np.zeros(len(M), dtype=int)
    for k in range(1, 33):
        P = (P @ M) % 3
        o[(o == 0) & (P == I).all(axis=(1, 2))] = k
        if o.all():
            return set(map(int, o))
    raise AssertionError("matrix order unresolved")

spectra = {
    1600: orders3(A) | {2*k for k in orders3((A @ cof) % 3)},
    # In PSL(2,25), nonidentity elements are unipotent of order 5
    # or belong to a cyclic torus of order (25 +/- 1)/2.
    2304: {5} | {k for k in range(1, 14) if 12 % k == 0 or 13 % k == 0},
}
print("stabilizer spectra:", {n: sorted(s) for n, s in spectra.items()}, flush=True)

# Construct the Ree group inside the adjoint F4(2), with roots
# scaled by 2. At q=2 the exceptional isogeny exchanges nodes 1,4
# and 2,3 without changing the nonzero root parameter.
S = [(0,2,-2,0), (0,0,2,-2), (0,0,0,2), (1,-1,-1,-1)]
R = set(product((-1,1), repeat=4))
for k in (1, 2):
    for inds in combinations(range(4), k):
        for signs in product((-2,2), repeat=k):
            v = [0]*4
            for i, t in zip(inds, signs):
                v[i] = t
            R.add(tuple(v))
R = sorted(R)
idx = {v: i for i,v in enumerate(R)}
assert len(R) == 48

def add(a,b,t=1):
    return tuple(x+t*y for x,y in zip(a,b))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def rootmat(a):
    neg = tuple(-x for x in a)
    d = a[0]
    b = (a[1]+d)//2
    c = (a[2]+2*b+d)//2
    e = (a[3]+2*c+d)//2
    h = 0
    for i, (n, s) in enumerate(zip((b,c,e,d), S)):
        k, rem = divmod(n*dot(s,s), dot(a,a))
        assert not rem
        h |= (k % 2) << (48+i)
    M = []
    for i, v in enumerate(R):
        y = 1 << i
        if v == neg:
            y ^= h ^ (1 << idx[a])
        elif v != a:
            p = 0
            while add(v,a,-p-1) in idx:
                p += 1
            j = 1
            while (w := add(v,a,j)) in idx:
                if comb(p+j,j) % 2:
                    y ^= 1 << idx[w]
                j += 1
        M.append(y)
    for i,s in enumerate(S):
        k = 2*dot(a,s)//dot(s,s)
        M.append((1 << (48+i)) ^ ((k % 2) << idx[a]))
    return M

def act(M,v):
    y = 0
    while v:
        t = v & -v
        y ^= M[t.bit_length()-1]
        v ^= t
    return y

def mul(*Ms):
    M = Ms[-1]
    for L in Ms[-2::-1]:
        M = [act(L,v) for v in M]
    return M

x = [rootmat(a) for a in S]
w = [mul(m, rootmat(tuple(-t for t in a)), m) for a,m in zip(S,x)]
mats = [mul(x[0],x[3]), mul(w[0],w[3]),
        mul(x[1],x[2],rootmat(add(S[1],S[2]))), mul(w[1],w[2],w[1],w[2])]

v0 = 1 << idx[(2,0,0,0)]
points, labels = [v0], {v0: 0}
for v in points:
    for M in mats:
        y = act(M,v)
        if y not in labels:
            labels[y] = len(points)
            points.append(y)
    assert len(points) <= 1755
n = len(points)
assert n == 1755
gens = [np.array([labels[act(M,v)] for v in points], dtype=np.uint16) for M in mats]
I = np.arange(n, dtype=np.uint16)

def inv(g):
    h = np.empty_like(g)
    h[g] = I
    return h

# All the following generators lie in the derived group T.
comm = [inv(a)[inv(b)[a[b]]] for a,b in combinations(gens,2)]
ds = {c.tobytes(): c for c in comm}
for g in gens:
    gi = inv(g)
    for c in comm:
        z = g[c[gi]]
        ds[z.tobytes()] = z
ds.pop(I.tobytes(), None)
ds = list(ds.values())

reps = [None]*n
reps[0] = I
orbit = [0]
for i in orbit:
    for g in ds:
        j = int(g[i])
        if reps[j] is None:
            reps[j] = g[reps[i]]
            orbit.append(j)
assert len(orbit) == n
ri = [inv(r) for r in reps]

# Enumerate the point stabilizer P using Schreier generators. Its
# certified size also checks that the commutators generate all of T.
def closure(gensP):
    queue = [I.tobytes()]
    seen = set(queue)
    for key in queue:
        p = np.frombuffer(key, dtype=np.uint16)
        for g in gensP:
            t = g[p].tobytes()
            if t not in seen:
                queue.append(t)
                seen.add(t)
        assert len(queue) <= N//n
    return seen

pg = []
P = {I.tobytes()}
for i in orbit:
    for g in ds:
        h = ri[g[i]][g[reps[i]]]
        if h.tobytes() not in P:
            pg.append(h)
            P = closure(pg)
    if len(P)*n == N:
        break
assert len(P)*n == N
print("verified orbit and stabilizer sizes:", n, len(P), flush=True)

hist = Counter()
for key in P:
    h = np.frombuffer(key, dtype=np.uint16)
    f = int(np.count_nonzero(h == I))
    p = h.tolist()
    seen = bytearray(n)
    order = 1
    for i in range(n):
        if not seen[i]:
            j, k = i, 0
            while not seen[j]:
                seen[j] = 1
                j, k = p[j], k+1
            order = lcm(order,k)
    hist[order,f] += 1

# Each element fixing f>0 points occurs in precisely f point
# stabilizers, so this gives its ambient order count without fusion guesses.
ambient = defaultdict(Fraction)
for (k,f), count in hist.items():
    ambient[k] += Fraction(n*count,f)
print("order counts from elements fixing a point:", sorted(ambient.items()))

# Add exactly the classes missed by the 1755 action, from the research log.
for k, size in [(3,166400), (6,1497600), (12,2*1497600), (13,2*1382400)]:
    ambient[k] += size
assert sum(ambient.values()) == N and all(v.denominator == 1 for v in ambient.values())
print("ambient order counts:", {k: int(v) for k,v in sorted(ambient.items())})
for degree, spec in spectra.items():
    absent = {k:int(v) for k,v in sorted(ambient.items()) if k not in spec}
    D = sum(absent.values())
    print("degree", degree, "absent orders and counts", absent,
          "sum", D, "lower bound", Fraction(D,N),
          "excess over threshold in elements", D - N*target)
```
