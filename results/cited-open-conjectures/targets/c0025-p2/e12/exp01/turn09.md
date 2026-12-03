```python
from fractions import Fraction
from math import gcd
import numpy as np

# Turn 8 found 56 exceptions, not zero. Use them to construct an action:
# any proper H containing this seven and a root must preserve those 56 roots.
I = np.eye(6, dtype=np.uint8)
W = np.array([3**i for i in range(36)], dtype=np.uint64)
raw = (np.arange(729)[:, None] // (3**np.arange(6)) % 3).astype(np.uint8)
G = 3265920

def mm(a, b):
    return (a @ b) % 3

def pw(a, n):
    z = I
    while n:
        if n & 1:
            z = mm(z, a)
        n >>= 1
        if n:
            a = mm(a, a)
    return z

def enc(a):
    return a.reshape(-1, 36).astype(np.uint64) @ W

def key(a):
    return np.minimum(enc(a), enc((2*a) % 3))

def dec(k):
    return (np.asarray(k, dtype=np.uint64)[:, None] // W % 3).astype(np.uint8).reshape(-1, 6, 6)

def adj(a):
    return np.swapaxes(a, -2, -1)

def refl(u):
    v = u.astype(int)
    return ((I-2*pow(int(v@v)%3, -1, 3)*np.outer(v,v)) % 3).astype(np.uint8)

def cyc(c):
    p = list(range(6))
    for j,k in zip(c,c[1:]+c[:1]):
        p[j] = k
    return I[:,p]

gens = [cyc([0,1,2]), cyc([1,2,3,4,5]), mm(refl(I[0]),refl(I[1])),
        mm(refl(I[:4].sum(axis=0)),refl(I[0]))]
cols = [
[1,3,9,27,81,243],[9,3,1,81,27,243],[9,2,6,27,81,243],
[3,9,2,486,54,162],[3,27,2,162,18,486],[3,1,54,486,18,162],
[243,81,54,9,1,6],[1,6,27,81,18,243],[3,2,27,18,81,243],
[41,77,71,53,162,486],[49,43,79,81,67,243],[49,41,77,67,81,243],
[43,49,41,53,162,486],[43,49,41,486,53,162],[43,79,71,486,162,53],
[49,41,77,243,67,81],[43,79,71,53,486,162],[49,41,77,81,243,67],
[41,71,53,77,162,486],[41,71,53,162,486,77]]
R = [raw[c].T.copy() for c in cols]
C = [G,1152,972,81,5,16,8,36,96,972,27,12,72,27,27,7,36,7,5832,27]
assert all(G%c==0 for c in C) and sum(G//c for c in C)==G
assert all(np.array_equal(mm(a,a.T),I) for a in R+gens)
x = R[15]

def orbitkeys(seed, expected):
    front = [int(key(seed)[0])]
    seen = set(front)
    while front:
        fresh = set()
        for i in range(0,len(front),4096):
            a = dec(front[i:i+4096])
            for s in gens:
                fresh.update(key(mm(s,mm(a,s.T))).tolist())
        fresh.difference_update(seen)
        seen.update(fresh)
        assert len(seen)<=expected
        front = list(fresh)
    assert len(seen)==expected
    return np.array(sorted(seen), dtype=np.uint64)

def lookup(k, a):
    j = np.searchsorted(k,a)
    assert np.all(j<len(k)) and np.array_equal(k[j],a)
    return j

rk = orbitkeys(R[18],G//C[18])
roots = dec(rk)
def rootperm(g):
    return lookup(rk,key(mm(g,mm(roots,g.T))))

px = rootperm(x)
rr = [rootperm(r) for r in roots]
def rootorbit(i):
    seen,todo = {i},[i]
    for j in todo:
        for v in (int(px[j]),int(rr[i][j])):
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen

orbs = [rootorbit(i) for i in range(len(rk))]
S = tuple(i for i,o in enumerate(orbs) if len(o)<len(rk))
assert len(S)==56 and all(orbs[i]==set(S) for i in S)
print("All 56 exceptional roots have exactly the SAME 56-root orbit;"
      " all other 504 give the full normal generating class.", flush=True)

steps = [rootperm(g) for g in gens]
sets, seen = [S],{S}
for t in sets:
    for p in steps:
        u = tuple(sorted(p[list(t)].tolist()))
        if u not in seen:
            seen.add(u)
            sets.append(u)
A = np.array(sets,dtype=np.uint16)
fix = [int(np.count_nonzero(np.all(np.sort(rootperm(g)[A],axis=1)==A,axis=1))) for g in R]
assert sum(f*(G//c) for f,c in zip(fix,C))==G
zero = [i for i,f in enumerate(fix,1) if f==0]

def result(label, ids):
    D = sum(G//C[i-1] for i in ids)
    print(label,"zero (local ID,centralizer)",[(i,C[i-1]) for i in ids],
          "D or certified D lower bound",D,"delta or lower bound",Fraction(D,G),
          "325D-89|G| or lower bound",325*D-89*G,flush=True)

print("56-root-set action: degree",len(A),"stabilizer",G//len(A),
      "fixed points by class",fix,flush=True)
result("56-root-set action (exact)",zero)
assert set(key(pw(R[i-1],3))[0] for i in (11,14,15,20)) <= set(rk)

# For fixed x of order 7, test ALL cyclic eights and twelves modulo conjugacy
# by <x>. A single class of each order makes the generator quotient exact.
def partners(j,order):
    k = orbitkeys(R[j-1],G//C[j-1])
    units = [i for i in range(1,order) if gcd(i,order)==1]
    least = np.empty_like(k)
    for i in range(0,len(k),4096):
        a = dec(k[i:i+4096])
        least[i:i+len(a)] = np.minimum.reduce([key(pw(a,u)) for u in units])
    ck = k[k==least]
    assert len(ck)*len(units)==len(k)
    step = np.empty(len(ck),dtype=int)
    for i in range(0,len(ck),4096):
        a = dec(ck[i:i+4096])
        step[i:i+len(a)] = lookup(ck,least[lookup(k,key(mm(x,mm(a,x.T))))])
    assert np.array_equal(np.sort(step),np.arange(len(ck)))
    start = np.arange(len(ck))
    best,z = start.copy(),start
    for _ in range(7):
        z = step[z]
        best = np.minimum(best,z)
    assert np.array_equal(z,start)
    reps = dec(ck[best==start])
    assert 7*len(reps)==len(ck)
    print("order",order,"elements",len(k),"cyclic subgroups",len(ck),
          "exhaustive pair representatives",len(reps),flush=True)
    return reps

def exhibits_root(z):
    z2 = mm(z,z)
    found = np.zeros(len(z),dtype=bool)
    for a in (z,z2,mm(z2,z),mm(z2,z2)):
        found |= np.isin(key(a),rk)
    return found

xp = [pw(x,i) for i in range(7)]
forced = {11,14,15,19,20}
for j,order in ((7,8),(12,12)):
    ys = partners(j,order)
    yp = [pw(ys,i) for i in range(1,order)]
    left = np.arange(len(ys))
    for b in range(1,order):
        for a in range(1,7):
            if len(left):
                left = left[~exhibits_root(mm(xp[a],yp[b-1][left]))]
    print("order",order,"pairs without a two-syllable root witness",len(left),flush=True)
    rng = np.random.default_rng(224+order)
    trials = 0
    while len(left) and trials<1200:
        z = I
        for _ in range(int(rng.integers(2,10))):
            a,b = int(rng.integers(1,7)),int(rng.integers(1,order))
            z = mm(z,mm(xp[a],yp[b-1][left]))
        left = left[~exhibits_root(z)]
        trials += 1
    print("order",order,"additional witness words",trials,
          "unresolved pair representatives",len(left),flush=True)
    if not len(left):
        forced.add(j)
    else:
        print("first unresolved generator columns",
              (ys[left[0]].T @ (3**np.arange(6))).tolist(),flush=True)

# Every Sylow seven is conjugate to <x>, even though its generators occupy
# two classes. Monotonicity transfers the root-set action's bound to H.
result("H has no seven",[16,18])
result("H has a seven and a root: lower bound from 56-root-set stabilizer",zero)
result("H has a seven but no root",sorted(forced))
print("All proper PSU4(3) stabilizers excluded:",
      all(325*sum(G//C[i-1] for i in ids)>89*G
          for ids in ([16,18],zero,forced)))
```
