```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from math import comb, gcd, prod
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

E = [tuple(int(i == j) for j in range(4)) for i in range(4)]
N = E + [tuple(E[i][k] + s*E[j][k] for k in range(4))
         for i, j in combinations(range(4), 2) for s in (-1, 1)]
N += [(1,) + p for p in product((-1, 1), repeat=3)]
bit = [1 << i for i in range(24)]
U = (1 << 24) - 1

def primitive(v):
    d = gcd(*v)
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)

gens = []
for r in [E[0], N[4], N[10], N[14], (1, 1, 1, 1)]:
    gens.append(tuple(N.index(primitive(tuple(dot(r, r)*x - 2*dot(r, v)*y
                                              for x, y in zip(v, r)))) for v in N))
identity = tuple(range(24))
group, queue = {identity}, [identity]
for p in queue:
    for g in gens:
        q = tuple(g[i] for i in p)
        if q not in group:
            group.add(q)
            queue.append(q)
assert len(group) == 576

tables = []
for p in group:
    row = []
    for k in (0, 8, 16):
        t = [0]
        for j in p[k:k+8]:
            t += [x | bit[j] for x in t]
        row.append(t)
    tables.append(row)

def cross3(a, b, c):
    def minor(i, j, k):
        return (a[i]*(b[j]*c[k]-b[k]*c[j]) - a[j]*(b[i]*c[k]-b[k]*c[i])
                + a[k]*(b[i]*c[j]-b[j]*c[i]))
    return (minor(1,2,3), -minor(0,2,3), minor(0,1,3), -minor(0,1,2))

I3, I4, planes = set(), set(), set()
for i, j, k in combinations(range(24), 3):
    w = cross3(N[i], N[j], N[k])
    if not any(w):
        continue
    triple = bit[i] | bit[j] | bit[k]
    I3.add(triple)
    f = 0
    for a, v in enumerate(N):
        if dot(v, w):
            I4.add(triple | bit[a])
        else:
            f |= bit[a]
    planes.add(f)
lines = set()
for i, j in combinations(range(24), 2):
    p = bit[i] | bit[j]
    lines.add(sum(b for b in bit if (p | b) not in I3))
assert max(f.bit_count() for f in planes) < 12
heavy = [f for f in lines if f.bit_count() >= 3]
flatlist = [*bit, *lines, *planes, U]

points = [tuple(s*x for s, x in zip(sgn, p))
          for h in (9,12,16) for p in permutations((2,4,8,h))
          for sgn in product((-1,1), repeat=4)]
full = []
for p in points:
    vals = [dot(p,v) for v in N]
    assert all(vals)
    full.append(sum(b for b,x in zip(bit,vals) if x < 0))
assert len(set(full)) == len(full) == 1152
fullnp = np.array(full, dtype=np.uint32)

def regions(S):
    x = np.zeros(1152, dtype=np.uint16)
    for j,b in enumerate(bits(S)):
        x |= ((fullnp & b) != 0).astype(np.uint16) << j
    return np.unique(x)

pop = np.array([i.bit_count() for i in range(4096)], dtype=np.uint8)
def polynomial(d):
    h = np.array([1], dtype=np.int64)
    for a in d:
        h = np.convolve(h, np.ones(a+1, dtype=np.int64))
    return h

D4 = regions(sum(bit[4:16]))
control = polynomial((1,3,3,5))
assert len(D4) == 192 and all(np.array_equal(np.bincount(pop[D4 ^ b], minlength=13), control)
                               for b in D4)
print("D4 control:", len(D4), control.tolist(), flush=True)

# For monic quartics with t^3 coefficient -12 and chi(1)=0,
# b2 and chi(-1) determine both remaining coefficients.
rootlookup = {}
for rest in combinations_with_replacement(range(1,10), 3):
    d = (1,) + rest
    if sum(d) == 12:
        key = (sum(x*y for x,y in combinations(d,2)), prod(x+1 for x in d))
        assert key not in rootlookup
        rootlookup[key] = d
possible_b2 = {k[0] for k in rootlookup}

def nice(S, d, rich):
    # Every same-block pair must lie on a line of size >=3. On any such
    # line a block occupies 0, 1, or all but one of its elements.
    adj = {b:0 for b in bits(S)}
    for f in rich:
        for b in bits(f):
            adj[b] |= f ^ b
    choices = {k:[] for k in d}
    def cliques(m, avail, k):
        if k in choices and all((z := (m & f).bit_count()) <= 1 or z == f.bit_count()-1
                                for f in rich):
            choices[k].append(m)
        if k < max(d):
            while avail:
                b = avail & -avail
                avail ^= b
                cliques(m | b, avail & adj[b], k+1)
    cliques(0, S, 0)
    if not all(choices.values()):
        return None
    flats = {f & S for f in flatlist} - {0}
    order = sorted(d, reverse=True)
    def search(parts, used):
        if len(parts) == 4:
            if not all(any((f&m).bit_count() == 1 for m in parts) for f in flats):
                return None
            if all((a|b|c|e) in I4 for a,b,c,e in product(*(tuple(bits(m)) for m in parts))):
                return tuple(parts)
            return None
        k = order[len(parts)]
        for m in choices[k]:
            if used & m or (parts and k == parts[-1].bit_count() and m <= parts[-1]):
                continue
            result = search(parts+[m], used|m)
            if result is not None:
                return result
        return None
    return search([], 0)

def badjoin(A):
    present = np.zeros(4096, dtype=bool)
    present[A] = True
    upper_and = np.full(4096, 4095, dtype=np.uint16)
    upper_and[A] = A
    for j in range(12):
        v = upper_and.reshape(-1, 2, 1 << j)
        v[:,0,:] &= v[:,1,:]
    bad = ~present[upper_and[np.bitwise_or.outer(A,A)]]
    if not bad.any():
        return None
    i,j = divmod(int(bad.argmax()), len(A))
    x,y = int(A[i]),int(A[j])
    union = x|y
    mins = []
    for z in sorted(map(int,A[(A & union) == union]), key=int.bit_count):
        if not any((w & z) == w for w in mins):
            mins.append(z)
            if len(mins) == 2:
                return x,y,*mins
    raise AssertionError("missing minimal upper bounds")

def inspect(S,d,parts):
    R = regions(S)
    target = polynomial(d)
    assert len(R) == sum(target) and np.array_equal(R, np.sort(R ^ 4095))
    mismatches, failures, successes = defaultdict(list), {}, []
    for b in map(int, R[R < 2048]):
        A = R ^ b
        h = np.bincount(pop[A], minlength=13)
        diff = np.flatnonzero(h != target)
        if len(diff):
            k = int(diff[0])
            mismatches[k,int(h[k])].append(b)
            continue
        w = badjoin(A)
        if w is None:
            successes.append(b)
        else:
            failures[b] = w
    n = len(bits_list := list(bits(S)))
    assert n == 12
    data = dict(indices=[b.bit_length()-1 for b in bits_list],
                blocks=[[b.bit_length()-1 for b in bits(m)] for m in parts],
                target=target.tolist(), regions=len(R),
                matches=2*(len(successes)+len(failures)), lattice_matches=2*len(successes))
    if not successes:
        data.update(mismatch_groups=dict(mismatches), join_witnesses=failures)
    else:
        data.update(good_base=successes[0])
        if failures:
            data.update(bad_matching_base=next(iter(failures.items())))
    return data

seen = bytearray(1 << 24)
low = [[i for i in range(4096) if i.bit_count() == k] for k in range(13)]
stage, weighted = Counter(), Counter()
byroots = defaultdict(Counter)
examples = {}
for hi in range(4096):
    for lo in low[12-hi.bit_count()]:
        S = (hi << 12) | lo
        if seen[S]:
            continue
        x,y,z = S & 255, (S >> 8) & 255, S >> 16
        orbit = {a[x]|b[y]|c[z] for a,b,c in tables}
        for v in orbit:
            seen[v] = 1
        weight = len(orbit)
        stage["rank4"] += 1
        weighted["rank4"] += weight
        rich = [g for f in heavy if (g := S & f).bit_count() >= 3]
        b2 = 66 - sum(comb(g.bit_count()-1,2) for g in rich)
        if b2 not in possible_b2:
            continue
        nr = len({v & S for v in full})
        d = rootlookup.get((b2,nr))
        if d is None:
            continue
        stage["integral"] += 1
        weighted["integral"] += weight
        byroots[d]["integral"] += 1
        parts = nice(S,d,rich)
        if parts is None:
            continue
        data = inspect(S,d,parts)
        good, match = data["lattice_matches"], data["matches"]
        cls = ("no polynomial base" if not match else "strict counterexample" if not good
               else "mixed matching bases" if good < match else "all matching bases lattice")
        for key in ("nice", cls):
            stage[key] += 1
            weighted[key] += weight
            byroots[d][key] += 1
        byroots[d]["matching bases over representatives"] += match
        byroots[d]["lattice matching bases over representatives"] += good
        if cls not in examples:
            examples[cls] = data
            print("FIRST", cls, data, flush=True)

assert weighted["rank4"] == comb(24,12) == sum(seen)
print("ORBIT COUNTS", dict(stage))
print("LABELED COUNTS", dict(weighted))
for d, row in sorted(byroots.items()):
    print("SIZES", d, dict(row))
print("Mask convention: compress the listed normal indices in increasing order; bit 1 means negative. "
      "Base complements have identical separation masks. Join witnesses are separation masks (x,y,u,v).")
```
