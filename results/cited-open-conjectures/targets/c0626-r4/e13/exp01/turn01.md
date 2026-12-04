```python
from itertools import combinations
from collections import Counter
from math import comb, factorial, prod

def independent(cols):
    piv = {}
    for x in cols:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if not x:
            return False
        piv[x.bit_length()] = x
    return True

def complement_orbits(r):
    # Odd r-bit masks are affine coordinates relative to an ordered affine basis.
    B = tuple(1 << i for i in range(r))
    E = tuple(x for x in range(1 << r) if x.bit_count() % 2 and x not in B)
    unseen = set(combinations(E, 11-r))
    swaps = []
    for i in range(r-1):
        a, b = B[i:i+2]
        swaps.append([x ^ (a|b) if bool(x&a) != bool(x&b) else x
                      for x in range(1 << r)])
    changes = {v: [[x ^ (v^a) if x&a else x for x in range(1 << r)]
                    for a in B if v&a] for v in E}
    ambient_frames = 32 * prod(32-(1 << i) for i in range(r-1))
    while unseen:
        start = unseen.pop()
        stack, rep, size = [start], start, 0
        while stack:
            t = stack.pop()
            rep = min(rep, t)
            size += 1
            for perm in swaps:
                u = tuple(sorted(perm[x] for x in t))
                if u in unseen:
                    unseen.remove(u)
                    stack.append(u)
            # Exchange basis point a with extra point v. The formerly
            # basic a becomes extra v in the new coordinates.
            for v in t:
                for perm in changes[v]:
                    u = tuple(sorted(v if x == v else perm[x] for x in t))
                    if u in unseen:
                        unseen.remove(u)
                        stack.append(u)
        C = B + rep
        frames = factorial(r) * sum(independent(z) for z in combinations(C, r))
        weight, rem = divmod(ambient_frames * size, frames)
        assert not rem
        yield tuple(sorted(x % (1 << (r-1)) for x in C)), weight

orbits = sorted(z for r in (5,6) for z in complement_orbits(r))
assert sum(w for C,w in orbits) == comb(32,11)
planes = [(a,b,a^b) for a,b in combinations(range(1,32),2) if b < (a^b)]
assert len(planes) == 155
I6 = list(combinations(range(11),6))

def marked(m,d):
    paired, spare = [], []
    for x in range(32):
        y = x^d
        if x >= y:
            continue
        t = min(m[x],m[y])
        paired.extend([(x,y)]*t)
        spare.extend([x]*(m[x]-t))
        spare.extend([y]*(m[y]-t))
    b = len(paired)
    if b < 6:
        return False
    if b >= 9:
        return True  # Three further whole d-pairs have six-term XOR d.
    # Reserve six edges. Fixing a maximal matching loses no choices,
    # since index copies at a given site are interchangeable for parity.
    for extra in combinations(paired, b-6):
        s = spare + [x for e in extra for x in e]
        assert len(s) == 11
        for i,j,k,l,h,n in I6:
            if s[i]^s[j]^s[k]^s[l]^s[h]^s[n] == d:
                return True
    return False

hist, failhist = Counter(), Counter()
survivors = []
weighted_bad = 0
for C,w in orbits:
    base = [int(x not in C) for x in range(32)]
    for p in range(32):
        m = base.copy()
        m[p] += 2
        bad = {d for d in range(1,32) if not marked(m,d)}
        missing = [K for K in planes if all(d in bad for d in K)]
        hist[len(bad)] += 1
        failhist[len(missing)] += 1
        weighted_bad += w*len(missing)
        if missing:
            survivors.append((sum(1<<x for x in C),p,sorted(bad),missing))
print("21-site orbits, labelled sets, kernel planes:", len(orbits),
      sum(w for C,w in orbits), len(planes))
print("unmarked-direction histogram (representative, p):", sorted(hist.items()))
print("missed-plane histogram (representative, p):", sorted(failhist.items()))
print("labelled (profile, plane) failures / total:", weighted_bad,
      "/", comb(32,11)*32*155)
print("surviving (representative, p) count:", len(survivors))
for mask,p,bad,ks in survivors[:30]:
    print("complement bitmask, repeated site, unmarked, missed planes:",
          hex(mask),p,bad,ks)
```
