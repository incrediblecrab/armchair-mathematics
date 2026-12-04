```python
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def ap(s):
    a, b, c, d, e = s
    return ((a, e), (b, e), (b, d), (c, d))

def bit(i, j):
    return 1 << (4*i + j)

# Check the claimed localization before using it to merge chains.
for s in combinations_with_replacement(range(8), 5):
    if all(y-x <= 1 or (x,y) == (0,7) for x,y in ap(s)):
        assert s[-1]-s[0] <= 1 or set(s) <= {0,1,6,7}

masks = np.arange(65536, dtype=np.int32)

def minima(ids):
    ids = np.asarray(ids, dtype=np.int32)
    up = np.zeros(65536, dtype=bool)
    up[ids] = True
    for i in range(16):
        t = up.reshape(-1, 2, 1 << i)
        t[:,1,:] |= t[:,0,:]
    keep = np.ones(len(ids), dtype=bool)
    for i in range(16):
        h = 1 << i
        keep &= ((ids & h) == 0) | ~up[ids ^ h]
    return ids[keep].tolist()

@cache
def local(p, q):
    rect = sum(bit(i,j) for i in range(p) for j in range(q))
    ok = (masks & rect) == masks
    for s in combinations(range(p+q), 5):
        h = sum(bit(i,j-p) for i,j in ap(s) if i < p <= j)
        ok &= (masks & h) != 0
    ids = np.flatnonzero(ok)
    small = minima(ids)
    print("local", (p,q), "admissible", len(ids), "minimal", len(small), flush=True)
    return small

@cache
def lookup(m):
    t = [0]*16
    for s in range(1,16):
        b = s & -s
        t[s] = t[s-b] | ((m >> (4*(b.bit_length()-1))) & 15)
    return t

def mul(a, t):
    return (t[a & 15] | (t[(a>>4) & 15]<<4) |
            (t[(a>>8) & 15]<<8) | (t[a>>12]<<12))

# Middle products from block 2 to block 7. A smaller achievable product
# can replace a larger one for ANY fixed end matrices: it forces only a
# subset of the blue closing edges, and each new local union is AP5-free.
@cache
def middle(dims):
    choices = local(*dims[-2:])
    if len(dims) == 2:
        return {m:(m,) for m in choices}
    prev = middle(dims[:-1])
    nxt = {}
    for m in choices:
        t = lookup(m)
        for a, chain in prev.items():
            c = mul(a,t)
            if c not in nxt:
                nxt[c] = chain + (m,)
    return {c:nxt[c] for c in minima(list(nxt))}

def var(base, i, j):
    return base + 4*i + j

def boundary(d):
    # Positive variables mean red: A=first matrix, Z=last, W=closing.
    A,Z,W,P,gate = 1,17,33,49,65
    vs = [(b,i) for b in (0,1,6,7) for i in range(d[b])]
    bases = {(0,1):A, (6,7):Z, (0,7):W}
    clauses = set()
    for s in combinations(vs, 5):
        lits = []
        for (u,i),(v,j) in ap(s):
            if u == v:
                continue
            if (u,v) not in bases:
                break  # permanently red
            lits.append(var(bases[u,v],i,j))
        else:
            assert lits
            if s[0][0] == 0 and s[-1][0] == 7 and any(b in (1,6) for b,i in s):
                lits.append(-gate)
            clauses.add(tuple(sorted(lits)))
    for i,u,v,j in product(range(d[0]),range(d[1]),range(d[6]),range(d[7])):
        clauses.add((-var(P,u,v), -var(A,i,u), -var(Z,v,j), -var(W,i,j)))
    return sorted(clauses)

def certify(d, mats):
    wrap = mats[0]
    for m in mats[1:]:
        wrap = mul(wrap,lookup(m))
    vs = [(b,i) for b in range(8) for i in range(d[b])]
    def red(x,y):
        b,i = x
        c,j = y
        if b == c:
            return False
        if c == b+1:
            return bool(mats[b] & bit(i,j))
        if (b,c) == (0,7):
            return not (wrap & bit(i,j))
        return True
    blue5 = sum(not any(red(x,y) for x,y in ap(s)) for s in combinations(vs,5))
    # Independently enumerate every possible increasing red eight-path.
    paths = cycles = reached = 0
    for s in product(*(range(n) for n in d)):
        if all(mats[b] & bit(s[b],s[b+1]) for b in range(7)):
            paths += 1
            reached |= bit(s[0],s[-1])
            cycles += int(red((0,s[0]),(7,s[-1])))
    assert reached == wrap and cycles == blue5 == 0
    print("CERTIFICATE", d, "red matrices (bit 4*i+j, zero-based)", mats,
          "blue closing mask", wrap, "red edges", sum(red(x,y) for x,y in combinations(vs,2)),
          "red MP8", paths, "red MC8", cycles, "blue AP5", blue5,
          "five-sets", 142506, flush=True)

tot = Counter()
for u,v in combinations_with_replacement(range(8),2):
    d = tuple(4-(i==u)-(i==v) for i in range(8))
    states = middle(d[1:7])
    weak = full = 0
    with Solver(name='g4', bootstrap_with=boundary(d)) as sol:
        for p,chain in states.items():
            ass = [var(49,i,j)*(1 if p & bit(i,j) else -1)
                   for i in range(d[1]) for j in range(d[6])]
            # First test local ends and block 1+8; then also test paths
            # meeting the wrap and one of blocks 2,7.
            if not sol.solve(assumptions=ass+[-65]):
                continue
            weak += 1
            if sol.solve(assumptions=ass+[65]):
                full += 1
                if not tot["full"] and full == 1:
                    pos = set(sol.get_model())
                    def read(base,n,k):
                        return sum(bit(i,j) for i,j in product(range(n),range(k))
                                   if var(base,i,j) in pos)
                    certify(d,(read(1,d[0],d[1]),)+chain+(read(17,d[6],d[7]),))
    tot.update(profiles=1, products=len(states), weak=weak, full=full,
               weak_profiles=int(weak>0), full_profiles=int(full>0))
    print("profile", ''.join(map(str,d)), "minimal products / ends-only viable / fully viable",
          len(states), weak, full, flush=True)
print("TOTAL", dict(tot))
```
