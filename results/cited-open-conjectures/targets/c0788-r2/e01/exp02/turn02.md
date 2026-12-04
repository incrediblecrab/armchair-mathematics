```python
from collections import Counter
from itertools import combinations
from math import comb, gcd

# Exhaust all inverse-pair cores at n=9, without a progression restriction.
n = 9
N = n*n
U = (1 << N) - 1
rows = U // ((1 << n) - 1)
low = [rows*((1 << x)-1) for x in range(n)]
xy = [(i % n, i // n) for i in range(N)]
neg = [(-x % n) + n*(-y % n) for x,y in xy]
rep = [min(i, neg[i]) for i in range(N)]
pairs = [i for i in range(1,N) if i == rep[i]]
primitive = {i for i in pairs if gcd(*xy[i],n) == 1}
assert len(pairs) == 40 and len(pairs) - len(primitive) == 4

def shift(s,i):
    x,y = xy[i]
    if x:
        s = ((s << x) & (U ^ low[x])) | ((s >> (n-x)) & low[x])
    if y:
        q = n*y
        s = ((s << q) & U) | (s >> (N-q))
    return s

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def direct_sums(A,k):
    return {sum(xy[i][0] for i in T)%n + n*(sum(xy[i][1] for i in T)%n)
            for T in combinations(A,k)}

# Every 8-pair core contains a primitive pair, and GL(2,Z/9) can
# map that pair to ±(1,0). Recover distinct unrooted cores by orbits.
perms = []
for a,c in xy:
    for b,d in xy:
        if gcd(a*d-b*c,n) == 1:
            perms.append(tuple(1 << rep[(a*x+b*y)%n + n*((c*x+d*y)%n)]
                               for x,y in xy))
assert len(perms) == 3888

seen = set()
orbits = []
rooted = rooted_expected = 0

def record(core,e,o):
    global rooted, rooted_expected
    rooted += 1
    assert not (o & 1)
    if core in seen:
        return
    P = tuple(members(core))
    A0 = P + tuple(neg[p] for p in P)
    assert len(set(A0)) == 2*(n-1)
    assert set(members(e)) == direct_sums(A0,n-1)
    assert set(members(o)) == direct_sums(A0,n)
    occupied = sum(1 << i for i in A0)
    outside = U & ~(occupied | e)  # E = -E.
    if outside:
        z = next(members(outside))
        A = A0 + (z,)
        S = direct_sums(A,n)
        assert len(set(A)) == 2*n-1 and not (e >> neg[z]) & 1 and 0 not in S
        print("COUNTEREXAMPLE n=9 P=", [xy[i] for i in P], "z=", xy[z],
              "0 in O=False, -z in E=False, |Sigma_9(A)|=", len(S), flush=True)
        raise SystemExit
    orbit = {sum(perm[i] for i in P) for perm in perms}
    assert not seen.intersection(orbit)
    seen.update(orbit)
    rooted_expected += sum(bool(M & (1 << 1)) for M in orbit)
    orbits.append((len(orbit), e.bit_count(), o.bit_count(),
                   outside.bit_count(), tuple(xy[i] for i in P)))

def search(core,e,o,avail,need):
    # Adding a pair ±p creates an odd zero iff p is in the old E.
    # E only grows. Drop all such classes before branching.
    avail &= ~e
    count = avail.bit_count()
    while count >= need:
        b = avail & -avail
        avail ^= b
        count -= 1
        i = b.bit_length()-1
        ee = e | shift(o,i) | shift(o,neg[i])
        oo = o | shift(e,i) | shift(e,neg[i])
        if need == 1:
            record(core|b,ee,oo)
        else:
            search(core|b,ee,oo,avail,need-1)

root = 1  # point index of (1,0)
search(1 << root, 1, (1 << root) | (1 << neg[root]),
       sum(1 << i for i in pairs if i != root), n-2)
assert rooted == rooted_expected
hist = Counter()
for size,ne,no,nz,P in orbits:
    hist[ne,no,nz] += size
print("n=9 all unrestricted cores", comb(40,8),
      "0 in O", comb(40,8)-len(seen), "0 not in O", len(seen),
      "rooted survivors", rooted, "GL orbits of survivors", len(orbits))
print("unrooted histogram (|E|, |O|, successful z):", dict(sorted(hist.items())))
for item in sorted(orbits)[:20]:
    print("orbit size, |E|, |O|, successful z, representative P:", item)
```
