```python
from collections import Counter
from itertools import combinations, permutations
from math import comb, lcm

# Catalogue-free screen: fix one order-5 subgroup X, then exhaust every
# possible second order-5 subgroup Y up to symmetries normalizing X.
n = 15
I = bytes(range(n))
pad = bytes(256 - n)
def table(p):
    return p + pad

def cycle_type(p):
    seen = bytearray(n)
    out = []
    for i in range(n):
        if not seen[i]:
            j, k = i, 0
            while not seen[j]:
                seen[j] = 1
                j, k = p[j], k + 1
            out.append(k)
    return tuple(sorted(out))

def partitions(m, lo=1):
    if not m:
        yield ()
    for i in range(lo, m + 1):
        for r in partitions(m - i, i):
            yield (i,) + r

# Value at each allowed cycle type is its fixed-label count on 1+15+105.
fixed = {}
for t in partitions(n):
    if all(sum(j for j in t if k % j == 0) <= 3
           for k in range(1, lcm(*t))):
        f = t.count(1)
        fixed[t] = 1 + f + comb(f, 2) + t.count(2)
assert fixed[(1,) * n] == 121

def perm(fn):
    return bytes(5*b + u for i in range(n) for b, u in [fn(*divmod(i, 5))])

x = perm(lambda b,u: (b, (u+1) % 5))
xp = [I]
for _ in range(4):
    xp.append(xp[-1].translate(table(x)))
xt = [table(z) for z in xp]
normalizers = [
    perm(lambda b,u: (b, (u + (b == 0)) % 5)),
    perm(lambda b,u: ((b+1) % 3, u)),
    perm(lambda b,u: (1-b if b < 2 else b, u)),
    perm(lambda b,u: (b, 2*u % 5)),
]
for g in normalizers:
    assert any(x.translate(table(g)) == g.translate(t) for t in xt[1:])

# Orbit representatives of unordered partitions into three sets of five.
def mask(S):
    return sum(1 << i for i in S)
blocks = {mask(S): S for S in combinations(range(n), 5)}
maps = [{m: mask(g[i] for i in S) for m,S in blocks.items()}
        for g in normalizers]
full = (1 << n) - 1
seen, reps = set(), []
for a,A in blocks.items():
    if 0 not in A:
        continue
    rest = [i for i in range(n) if i not in A]
    for tail in combinations(rest[1:], 4):
        b = mask((rest[0],) + tail)
        root = tuple(sorted((a, b, full ^ a ^ b)))
        if root in seen:
            continue
        orb = [root]
        seen.add(root)
        for t in orb:
            for g in maps:
                z = tuple(sorted(g[m] for m in t))
                if z not in seen:
                    seen.add(z)
                    orb.append(z)
        reps.append((root, len(orb)))
assert len(seen) == 126126
print("partitions, normalizer orbits:", len(seen), len(reps), flush=True)

def cycles(S, modulo_power):
    # Encode partial permutations in disjoint byte positions for bitwise OR.
    ans = []
    for tail in permutations(S[1:]):
        seq = (S[0],) + tail
        powers = [sum(seq[(j+k) % 5] << (8*i) for j,i in enumerate(seq))
                  for k in range(1, 5)]
        if not modulo_power or powers[0] == min(powers):
            ans.append(powers[0])
    assert len(ans) == (6 if modulo_power else 24)
    return ans

def classify(y):
    if y in xp:
        return ("same C5",)
    yt = table(y)
    for yy in (y, y.translate(yt)):
        for t in xt[1:]:
            if cycle_type(yy.translate(t)) not in fixed:
                return ("product violates fixity",)

    # Exhaust <x,y>. Fixity <= 3 makes its action free on ordered
    # quadruples, so its order cannot exceed 15*14*13*12.
    q, S = [I], {I}
    burnside = 121
    invol = []
    for p in q:
        for t in (xt[1], yt):
            z = p.translate(t)
            if z in S:
                continue
            typ = cycle_type(z)
            if typ not in fixed:
                return ("closure violates fixity",)
            S.add(z)
            if len(S) > 32760:
                return ("closure exceeds order bound",)
            q.append(z)
            burnside += fixed[typ]
            if typ[-1] == 2:
                invol.append((z, table(z), fixed[typ]))
    order = len(q)
    assert burnside % order == 0
    d = burnside // order
    if d % 2 == 0:
        return ("even d on generated group", order, d)
    for j,(a,at,fa) in enumerate(invol):
        for b,bt,fb in invol[:j]:
            c = a.translate(bt)
            if c == b.translate(at):
                v = 121 + fa + fb + fixed[cycle_type(c)]
                assert v % 4 == 0
                if (v // 4) % 2 == 0:
                    return ("even d on Klein four", order, d, v // 4)
    return ("survivor", order, d)

sample, weighted, survivors = Counter(), Counter(), {}
for root, mult in reps:
    A,B,C = (cycles(blocks[m], j == 0) for j,m in enumerate(root))
    for a in A:
        for b in B:
            ab = a | b
            for c in C:
                y = (ab | c).to_bytes(n, "little")
                k = classify(y)
                sample[k] += 1
                weighted[k] += mult
                if k[0] == "survivor":
                    survivors.setdefault(k, list(y))
assert sum(weighted.values()) == 126126 * 6 * 24**2
assert weighted["same C5",] == 1
print("outcome: tested representatives (partition reduction only), actual subgroups")
for k in sorted(sample):
    print(k, sample[k], weighted[k])
print("surviving distinct-subgroup examples:", survivors)

# If X is unique it is normal. Its three 5-orbits are blocks. The
# stabilizer of a block acts faithfully there by fixity, and normalizes
# the restricted 5-cycle subgroup. Compute this last normalizer exactly.
normalizer5 = sum(any(all(p[(i+1) % 5] == (p[i]+k) % 5 for i in range(5))
                      for k in range(1,5)) for p in permutations(range(5)))
print("normalizer on one block:", normalizer5,
      "transitive group order bound if X unique:", 3*normalizer5)
```
