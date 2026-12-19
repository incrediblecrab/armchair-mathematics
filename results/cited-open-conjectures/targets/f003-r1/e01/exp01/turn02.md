```python
from collections import Counter, deque
from itertools import permutations
from math import factorial
from pathlib import Path

targets = {15, 21, 33}

# A nonabelian simple displacement group T is transitive, so for a right
# translation s the table must be the T-conjugacy orbit of s in Aut(T).
# Only orbits of size 15, 21 or 33 need an operation table.
def mul(a, b):
    return bytes(a[i] for i in b)

def inv(a):
    b = bytearray(len(a))
    for i, j in enumerate(a):
        b[j] = i
    return bytes(b)

def group(gens):
    one = bytes(range(len(gens[0])))
    seen = {one}
    todo = [one]
    while todo:
        a = todo.pop()
        for g in gens:
            b = mul(g, a)
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return seen

def inspect(label, ambient, generators):
    remain = set(ambient)
    counts = Counter()
    rules = [(g, inv(g)) for g in generators]
    while remain:
        a = remain.pop()
        orbit = [a]
        for x in orbit:
            for g, h in rules:
                b = mul(g, mul(x, h))
                if b in remain:
                    remain.remove(b)
                    orbit.append(b)
        n = len(orbit)
        if n not in targets:
            continue
        ix = {x:i for i, x in enumerate(orbit)}
        T = [[ix[mul(y, mul(x, inv(y)))] for y in orbit] for x in orbit]
        assert all(T[i][i] == i for i in range(n))
        assert all(len({T[i][j] for i in range(n)}) == n for j in range(n))
        rows = {len(set(row)) for row in T}
        assert len(rows) == 1
        width = rows.pop()
        counts[n, width] += 1
        if width == n:
            print("LATIN TABLE", label, T, flush=True)
    print(label, "orbit counts by (size, distinct outputs in each row):",
          dict(sorted(counts.items())), flush=True)

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

alternating = {}
for k in range(5, 34):
    hits = []
    for part in partitions(k):
        c = Counter(part)
        cent = 1
        for j, m in c.items():
            cent *= j**m * factorial(m)
        splits = all(j % 2 and m == 1 for j, m in c.items())
        size = factorial(k) // cent // (1 + int(splits))
        if size in targets:
            hits.append((part, size))
    if hits:
        alternating[k] = hits
print("A_k conjugation on S_k, all matching cycle types:", alternating)
for k in alternating:
    one = list(range(k))
    gens = []
    for j in range(2, k):
        a = one.copy()
        a[0], a[1], a[j] = 1, j, 0
        gens.append(bytes(a))
    inspect("A_%d in S_%d" % (k,k), map(bytes, permutations(range(k))), gens)

# All Aut(PSL(2,q)) = PΓL(2,q), including the extra automorphisms of A6
# via q=9. Enumerate exact finite fields in a polynomial basis, using
# only moduli for which every nonzero element passes the inverse check.
ext = {4:(2,[1,1]), 8:(2,[1,1,0]), 9:(3,[1,0]),
       16:(2,[1,1,0,0]), 25:(5,[2,0]), 27:(3,[1,2,0]),
       32:(2,[1,0,1,0,0])}

def projective(q):
    p, f = ext.get(q, (q,[0]))
    e = len(f)
    def digits(x):
        return [(x // p**i) % p for i in range(e)]
    def pack(a):
        return sum((v % p)*p**i for i,v in enumerate(a))
    ds = list(map(digits, range(q)))
    def prod(x, y):
        v = [0]*(2*e-1)
        for i,u in enumerate(ds[x]):
            for j,w in enumerate(ds[y]):
                v[i+j] += u*w
        for i in range(2*e-2, e-1, -1):
            for j,w in enumerate(f):
                v[i-e+j] -= v[i]*w
        return pack(v[:e])
    M = [[prod(x,y) for y in range(q)] for x in range(q)]
    assert all(set(row) == set(range(q)) for row in M[1:])
    def power(x,n):
        r = 1
        for _ in range(n):
            r = M[r][x]
        return r
    primitive = next(x for x in range(1,q)
                     if len({power(x,k) for k in range(q-1)}) == q-1)
    def affine_perm(images):
        return bytes(list(images)+[q])
    translations = [affine_perm(pack([u+v for u,v in zip(ds[x],ds[p**j])])
                                for x in range(q)) for j in range(e)]
    inversion = bytes([q] + [M[p-1][M[x].index(1)] for x in range(1,q)] + [0])
    dil = affine_perm(M[primitive])
    frob = affine_perm(power(x,p) for x in range(q))
    inner_gens = translations + [inversion, mul(dil,dil)]
    ambient = group(translations + [inversion, dil, frob])
    assert len(ambient) == e*q*(q*q-1)
    inspect("PSL(2,%d) in PΓL" % q, ambient, inner_gens)

for q in (4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32):
    order = q*(q*q-1)//(1 if q%2==0 else 2)
    if any(order % n == 0 for n in targets):
        projective(q)

# Check only the supplied working directory for offline catalogue data.
cwd = Path.cwd()
print("local catalogue-like files:", [
    str(p.relative_to(cwd)) for p in cwd.rglob("*")
    if p.is_file() and any(s in p.name.lower() for s in
                            ("quandle","transgrp","primgrp","racklib","rig.g"))
][:40])
```
