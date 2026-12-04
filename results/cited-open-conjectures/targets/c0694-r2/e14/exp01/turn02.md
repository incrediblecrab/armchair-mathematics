```python
from itertools import combinations, product
from collections import Counter

def perm(s):
    return tuple(int(c, 16) for c in s)

def hx(p):
    return ''.join(format(x, 'x') for x in p)

def mul(p, q):
    return tuple(q[x] for x in p)

def inv(p):
    return tuple(sorted(range(len(p)), key=p.__getitem__))

def swap(n, i, j):
    p = list(range(n))
    p[i], p[j] = p[j], p[i]
    return tuple(p)

def gf(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return c

E = tuple(range(11))
W = swap(11, 0, 1)
hg = [
    [x ^ 1 for x in range(8)] + [8],
    [gf(2, x) for x in range(8)] + [8],
    [8] + [next(y for y in range(1, 8) if gf(x, y) == 1) for x in range(1, 8)] + [0],
    [gf(x, x) for x in range(8)] + [8],
]
hg = [(0, 1) + tuple(2+x for x in g) for g in hg]
H, todo = {E}, [E]
while todo:
    p = todo.pop()
    for g in hg:
        t = mul(p, g)
        if t not in H:
            H.add(t)
            todo.append(t)
K = [tuple((a*x+b) % 11 for x in E) for a in (1, 3, 9, 5, 4) for b in E]
WH = {mul(W, h) for h in H}
assert len(H) == 1512 and len(set(K)) == 55 and H.isdisjoint(WH)

# Sparse compatibility table from turn 1: q-class, r-class, (source,target).
rows = [
    (1, '0123456789a', '10 70 01 71 32 23 54 64 45 65 75 46 56 07 17 57'),
    (0, '02468a13579', '50 60 41 51 22 33 14 74 05 15 55 06 76 47 67 77'),
    (0, '01259648a73', '14 74 05 06'),
    (0, '012a6359748', '50 60 41 47'),
    (1, '0132684a597', '54 64 45 46'),
    (1, '015372846a9', '10 70 01 07'),
]
rclass, reps, ok = {}, [], set()
for z, (u, s, pairs) in enumerate(rows):
    r = perm(s)
    cosets = {min(mul(k, t) for k in K) for t in (mul(r, k) for k in K)}
    reps.append(sorted(cosets))
    for t, k in product(cosets, K):
        v = mul(k, t)
        assert v not in rclass
        rclass[v] = z
    for ab in pairs.split():
        a, b = map(int, ab)
        ok.add((u, a, z, b))
assert len(ok) == 48 and list(map(len, reps)) == [1, 1, 11, 11, 11, 11]
for t, z in rclass.items():
    iz = rclass[inv(t)]
    assert all((u, b, iz, a) in ok for u, a, zz, b in ok if zz == z)

# Normalize the anchor to P_b. A second slice has an actual left transport
# (11 i)u and right transport r, not a separately chosen pair-table entry.
allr = sum(reps, [])
rpair = {(r, t): rclass.get(mul(r, inv(t)), -1) for r, t in product(allr, repeat=2)}
s = {(i, u): mul(swap(12, 11, i), v+(11,)) for i in range(12)
     for u, v in enumerate((E, W))}

def delete11(p):
    return tuple(p[11] if x == 11 else x for x in p[:11])

def qclass(i, u, j, v):
    q = delete11(mul(inv(s[j, v]), s[i, u]))
    return 0 if q in H else 1 if q in WH else -1

qc = {(i, u, j, v): qclass(i, u, j, v)
      for i, j in combinations(range(12), 2) for u, v in product(range(2), repeat=2)}
edges, by_groups = Counter(), Counter()
singles = doubles = triples = 0
best = None
best_groups = 0
for b in range(8):
    states = sorted((u, a, r) for u, a, z, dst in ok if dst == b for r in reps[z])
    assert len(states) == len(set(states))
    assert all((qc[i,u,11,0], a, rclass[r], b) in ok
               for i in range(11) for u,a,r in states)
    singles += 1
    doubles += 11 * len(states)
    n3 = 0
    for i, j in combinations(range(11), 2):
        if all(qc[i,u,j,v] == -1 for u,v in product(range(2), repeat=2)):
            continue
        for (u,a,r), (v,c,t) in product(states, repeat=2):
            z = rpair[r,t]
            if (qc[i,u,j,v], a, z, c) not in ok:
                continue
            edges[i,j] += 1
            n3 += 1
            # Output stabilizers are the conjugates r^-1 K r of the specified K.
            groups = len({frozenset(mul(mul(inv(y), k), y) for k in K)
                          for y in (E, r, t)})
            by_groups[groups] += 1
            if groups > best_groups:
                best_groups = groups
                best = [(11,b,hx(s[11,0]),hx(E)), (i,a,hx(s[i,u]),hx(r)),
                        (j,c,hx(s[j,v]),hx(t))]
    triples += n3
    print("anchor, choices per finite slot, compatible triples:", b, len(states), n3)
print("normalized parameter assignments of size 1,2,3:", singles, doubles, triples)
print("edges between finite slots:", sorted(edges.items()))
upper = max(k for k in range(12) if any(
    all(e in edges for e in combinations(I,2)) for I in combinations(range(11),k)))
assert triples and upper == 2
print("exact maximum including anchor:", 1 + upper)
print("triples by number of distinct conjugates of K:", sorted(by_groups.items()))
print("maximally distinct example (slot,packet,left12,right11):", best)
```
