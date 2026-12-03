```python
import numpy as np
from fractions import Fraction

# Can any omitted PSU4(3) catalogue entry do better? Test whether every
# subgroup containing a seven must omit the classes of orders 8, 9 and 12.
# Work in the same projective orthogonal model and class numbering as turn 7.
I = np.eye(6, dtype=np.uint8)
W = np.array([3**i for i in range(36)], dtype=np.uint64)
raw = (np.arange(729)[:, None] // (3**np.arange(6)) % 3).astype(np.uint8)

def mm(a, b):
    return (a @ b) % 3

def power(a, k):
    v = I
    while k:
        if k & 1:
            v = mm(v, a)
        a = mm(a, a)
        k >>= 1
    return v

def enc(v):
    return v.reshape(-1, 36).astype(np.uint64) @ W

def dec(keys):
    return (np.asarray(keys, dtype=np.uint64)[:, None] // W % 3).astype(np.uint8).reshape(-1, 6, 6)

def scalar(a):
    return np.all(a == I, axis=(-2,-1)) | np.all(a == 2*I, axis=(-2,-1))

def cyc(c):
    p = list(range(6))
    for j,k in zip(c,c[1:]+c[:1]):
        p[j] = k
    return I[:,p]

def refl(u):
    v = u.astype(int)
    return ((I-2*pow(int(v@v)%3,-1,3)*np.outer(v,v))%3).astype(np.uint8)

gens = [cyc([0,1,2]), cyc([1,2,3,4,5]), mm(refl(I[0]),refl(I[1])),
        mm(refl(I[:4].sum(axis=0)),refl(I[0]))]
assert all(np.array_equal(mm(g,g.T),I) for g in gens)

def lift(cols, odd_order=None):
    v = raw[cols,:].T.copy()
    assert np.array_equal(mm(v,v.T),I)
    if odd_order is not None:
        if np.array_equal(power(v,odd_order),2*I):
            v = (2*v)%3
        assert np.array_equal(power(v,odd_order),I)
    return v

def conj_orbit(seed, expected):
    front = [int(enc(seed)[0])]
    seen = set(front)
    while front:
        fresh = set()
        for start in range(0,len(front),8000):
            a = dec(front[start:start+8000])
            for g in gens:
                fresh.update(enc(mm(g,mm(a,g.T))).tolist())
        fresh.difference_update(seen)
        seen.update(fresh)
        front = list(fresh)
        assert len(seen) <= expected
    assert len(seen) == expected
    return np.array(sorted(seen), dtype=np.uint64)

G = 3265920
x = lift([49,41,77,243,67,81],7)                     # class 16
t = lift([41,71,53,77,162,486],3)                     # class 19
eight = lift([243,81,54,9,1,6])                        # class 7
twelve = lift([49,41,77,67,81,243])                    # class 12
rootkeys = conj_orbit(t,G//5832)
roots = dec(rootkeys)
def onroots(g):
    k = enc(mm(g,mm(roots,g.T)))
    j = np.searchsorted(rootkeys,k)
    assert np.all(j<len(roots)) and np.array_equal(rootkeys[j],k)
    return j.tolist()

# For each root element r, enumerate its whole <x,r>-conjugacy orbit.
# If it contains all G-conjugates of r then <x,r>=G, by verified simplicity.
px = onroots(x)
lengths = []
for i,r in enumerate(roots):
    pr = onroots(r)
    todo, seen = [i], {i}
    for v in todo:
        for j in (px[v],pr[v]):
            if j not in seen:
                seen.add(j)
                todo.append(j)
    lengths.append(len(seen))
print("root elements, conjugacy-orbit histogram under <fixed seven, root>:",
      len(roots),dict(zip(*[a.tolist() for a in np.unique(lengths,return_counts=True)])),
      flush=True)
assert min(lengths) == len(roots)

ninecols = [[49,43,79,81,67,243],[43,49,41,486,53,162],
            [43,79,71,486,162,53],[41,71,53,162,486,77]]
for c in ninecols:
    a = lift(c,9)
    assert int(enc(power(a,3))[0]) in set(rootkeys.tolist())
print("Every one of the four order-nine classes cubes to class 19.",flush=True)

# Take one actual generator for every Sylow 7, without assuming its
# normalizer structure. Derive which powers stay in this element class.
sevenkeys = conj_orbit(x,G//7)
seven_set = set(sevenkeys.tolist())
exps = [j for j in range(1,7) if int(enc(power(x,j))[0]) in seven_set]
del seven_set
seven = []
for i in range(0,len(sevenkeys),8000):
    keys = sevenkeys[i:i+8000]
    a = dec(keys)
    smallest = np.minimum.reduce([enc(power(a,j)) for j in exps])
    seven.append(a[keys==smallest])
seven = np.concatenate(seven)
assert len(seven)*6 == 2*G//7
print("Class-preserving powers of a seven:",exps,"distinct Sylow sevens:",len(seven),
      flush=True)

def order_nine(z):
    z3 = mm(mm(z,z),z)
    return scalar(mm(mm(z3,z3),z3)) & ~scalar(z3)

# Exhaust all Sylow 7 subgroups for each fixed y. Each discarded row has
# a specific word of projective order nine in <P,y>. The fixed seed chooses
# only the order of witness tests; no subgroup or element class is sampled.
for y,order in ((eight,8),(twelve,12)):
    assert scalar(power(y,order))
    assert not any(scalar(power(y,j)) for j in range(1,order))
    yy = [power(y,j) for j in range(order)]
    remaining = seven
    for b in range(1,order):
        for a in range(1,7):
            if len(remaining):
                z = mm(power(remaining,a),yy[b])
                remaining = remaining[~order_nine(z)]
    print("order",order,"unresolved after all two-syllable words:",len(remaining),flush=True)
    rng = np.random.default_rng(224+order)
    trials = 0
    while len(remaining) and trials < 800:
        z = I
        for _ in range(int(rng.integers(2,8))):
            a,b = int(rng.integers(1,7)),int(rng.integers(1,order))
            z = mm(z,mm(power(remaining,a),yy[b]))
        remaining = remaining[~order_nine(z)]
        trials += 1
    print("order",order,"extra words:",trials,"unresolved:",len(remaining),flush=True)
    assert len(remaining)==0

central = [3265920,1152,972,81,5,16,8,36,96,972,27,12,72,27,27,7,36,7,5832,27]
assert sum(G//c for c in central)==G
for case, ids in (("seven absent",[16,18]),("seven present",[7,11,12,14,15,19,20])):
    D0 = sum(G//central[j-1] for j in ids)
    print(case,"forced zero (local ID,centralizer)",[(j,central[j-1]) for j in ids],
          "D lower bound",D0,"delta lower bound",Fraction(D0,G),
          "325D0-89|G|",325*D0-89*G)
print("Every proper stabilizer in PSU4(3) is covered, independent of catalogue access.")
```
