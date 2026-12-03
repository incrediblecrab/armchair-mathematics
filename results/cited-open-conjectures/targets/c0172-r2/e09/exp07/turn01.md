```python
from itertools import product
from collections import Counter
from functools import reduce
from operator import or_

# A simultaneous positive certificate for all markings: use only unmarked-core
# colorings in which every markable triangle is rainbow. Adding a guard then
# preserves all old masks and gives the guard three colors.
def wheel_faces(r, h):
    return [(v, r[(i+1) % 5], h) for i, v in enumerate(r)]

ring = tuple(range(5))
cap = wheel_faces(ring, 5)
junction = (wheel_faces((0,1,2,6,5), 7) +
            wheel_faces((0,5,6,3,4), 8) + [(2,3,6)])

def adjacency(faces):
    A = {}
    for f in faces:
        for i,v in enumerate(f):
            u = f[(i+1) % len(f)]
            A.setdefault(v,set()).add(u)
            A.setdefault(u,set()).add(v)
    return A

def mask(colors):
    return reduce(or_, (1 << c for c in colors), 0)

words = [w for w in product(range(3), repeat=5)
         if all(w[i] != w[i-1] for i in ring)]
def local_table(tris, interiors):
    A = adjacency(tris)
    T = {}
    for w in words:
        states = set()
        for ext in interiors:
            c = w + ext
            if any(len({c[i] for i in t}) != 3 for t in tris):
                continue
            m = [mask(c[u] for u in A[v]) for v in range(len(c))]
            if all(m[v].bit_count() >= min(3,len(A[v])) for v in range(5,len(c))):
                states.add(tuple(m[:5]))
        T[w] = states
    return T

C = local_table(cap, [(3,)])
J = local_table(junction, [(x,y,3,3) for x,y in product(range(3),repeat=2)])
single = lambda w: next(i for i in ring if w.count(w[i]) == 1)
assert all(C[w] and bool(J[w]) == (single(w) != 0) for w in words)
assert all(all(m & 8 for m in state) for T in (C,J) for w in words for state in T[w])
print("Simultaneous-marking subtable, labeled words / distinct (word,five actual masks):",
      [(sum(map(bool,T.values())), sum(map(len,T.values()))) for T in (C,J)])

# Generalized Petersen G(10,2), keeping the face orders as port labels.
pent = [tuple(10+j for j in range(p,10,2)) for p in (0,1)]
pent += [(i,(i+1)%10,(i+2)%10,10+(i+2)%10,10+i) for i in range(10)]
def scaffold(slit):
    F = []
    k = 20
    for f in pent:
        if 0 not in f:
            F.append(f)
        elif slit:
            F.append(tuple(k if v == 0 else v for v in f))
            k += 1
    return F

def portfolio(F):
    A = adjacency(F)
    assert len(A) - sum(map(len,A.values()))//2 + len(F) == 1
    c = {}
    order = []
    while len(order) < len(A):
        v = max((v for v in A if v not in order),
                key=lambda v:(len(A[v].intersection(order)),len(A[v]),-v))
        order.append(v)
    c[order[0]], c[order[1]] = 0,1
    assert order[1] in A[order[0]]
    patterns = set()
    counts = [0,0]
    def visit(i):
        if i == len(order):
            counts[0] += 1
            if any(len({c[u] for u in nb}) < 2 for nb in A.values()):
                return
            counts[1] += 1
            patterns.add(tuple(single(tuple(c[v] for v in f)) for f in F))
            return
        v = order[i]
        banned = {c[u] for u in A[v] if u in c}
        for z in range(3):
            if z not in banned:
                c[v] = z
                visit(i+1)
                del c[v]
    visit(2)
    return sorted(patterns), counts

# Count the union of products prod_i({0,...,4} minus singleton_i).
# A cap accepts all five declarations. A reflected junction has the same
# singleton test, since its distinguished port 0 is fixed by the reflection.
def coverage(P, n):
    k = n//2
    tail = list(product(range(5),repeat=n-k))
    full = (1 << len(tail))-1
    accept = []
    for i in range(n-k):
        row = []
        for j in ring:
            b = bytearray((len(tail)+7)//8)
            for t,q in enumerate(tail):
                if q[i] != j:
                    b[t//8] |= 1 << (t%8)
            row.append(int.from_bytes(b,'little'))
        accept.append(row)
    suf = []
    for p in P:
        b = full
        for i,z in enumerate(p[k:]):
            b &= accept[i][z]
        suf.append(b)
    pre = [[sum(1<<u for u,p in enumerate(P) if p[i] != j) for j in ring]
           for i in range(k)]
    good = 0
    first = None
    def walk(prefix, keep):
        nonlocal good, first
        if not keep:
            if first is None:
                first = prefix + (0,)*(n-len(prefix))
            return
        if len(prefix) < k:
            for j in ring:
                walk(prefix+(j,),keep & pre[len(prefix)][j])
            return
        union = 0
        while keep and union != full:
            bit = keep & -keep
            union |= suf[bit.bit_length()-1]
            keep ^= bit
        good += union.bit_count()
        if first is None and union != full:
            holes = full ^ union
            first = prefix + tail[(holes & -holes).bit_length()-1]
    walk((),(1<<len(P))-1)
    return good, 5**n, first

for slit in (False,True):
    F = scaffold(slit)
    P, counts = portfolio(F)
    print("slit" if slit else "deleted", "faces", F,
          "proper/dynamic scaffold colorings mod S3", counts,
          "singleton patterns",len(P),flush=True)
    print("certified / orientation vectors / first NOT certified",coverage(P,len(F)),flush=True)
```
