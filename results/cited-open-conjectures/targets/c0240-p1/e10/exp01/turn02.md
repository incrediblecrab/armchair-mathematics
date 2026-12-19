```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from random import Random

# Close the one- and two-run strata, including the ones left by the anchor
# bound. A target substitution may create extra W equalities, but must kill
# every source equality and keep all ten D points distinct. On anchored
# holes x-y this gives a well-defined map: a common placement is witnessed
# by equal W labels x-y-z. The map is injective on each compatible pair's
# union because that union fits in one translate of D.
ALL = (1 << 1024) - 1
LOW = [sum(1 << x for x in range(1024) if not x & (1 << j)) for j in range(10)]

def permute_xor(mask, col):
    while col:
        b = col & -col
        lo = LOW[b.bit_length()-1]
        mask = ((mask & lo) << b) | ((mask >> b) & lo)
        col -= b
    return mask

def rank(cols):
    piv = {}
    for c in cols:
        while c and c.bit_length() in piv:
            c ^= piv[c.bit_length()]
        if c:
            piv[c.bit_length()] = c
    return len(piv)

certs, failures = {}, set()
def basis(n, D):
    # Cache only identical target instances. Discovery is randomized;
    # acceptance is an independent exact rank check on every translate.
    D = tuple(sorted(D))
    key = n, D
    if key in certs:
        return True
    if key in failures:
        return False
    rng = Random(n + sum(1 << x for x in D))
    blocks = [tuple((x+t) % n for x in D) for t in range(n)]
    incident = [tuple((x-d) % n for d in D) for x in range(n)]
    rest = sorted(set(range(n)) - set(D))
    for trial in range(96):
        if trial:
            rng.shuffle(rest)
        spans, cols = [1]*n, [0]*n
        for i, x in enumerate(list(D) + rest):
            forbidden = 0
            for t in incident[x]:
                forbidden |= spans[t]
            allowed = ALL ^ forbidden
            if not allowed:
                break
            if i < 10:
                c = 1 << i
            else:
                r = rng.randrange(1024)
                tail = allowed >> r
                c = (r + (tail & -tail).bit_length()-1 if tail
                     else (allowed & -allowed).bit_length()-1)
            assert (allowed >> c) & 1
            cols[x] = c
            for t in incident[x]:
                spans[t] |= permute_xor(spans[t], c)
        else:
            assert all(rank(cols[x] for x in block) == 10 for block in blocks)
            certs[key] = tuple(cols)
            return True
    failures.add(key)
    return False

def rotr(m, t, n):
    return (m >> t) | ((m & ((1 << t)-1)) << (n-t))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def passes_anchor(n, D):
    P = [0]*1024
    single = [sum(1 << ((x-y) % n) for y in D) for x in D]
    for h in range(1, 1024):
        b = h & -h
        q = single[b.bit_length()-1]
        P[h] = q if b == h else q & P[h-b]
    freq = Counter(P[1:])
    bysize = {k: [(m,w) for m,w in freq.items() if m.bit_count() >= k]
              for k in range(2, 11)}
    seen = set()
    for a in freq:
        k = a.bit_count()
        if k < 2:
            continue
        a = min(rotr(a,t,n) for t in bits(a))
        if a in seen:
            continue
        seen.add(a)
        eligible = bysize[k]
        if 1 + k*sum(w for m,w in eligible) < 1025:
            continue
        earlier, U = 0, 1
        for t in bits(a):
            seen_here = rotr(earlier, t, n)
            U += sum(w for m,w in eligible if not m & seen_here)
            earlier |= 1 << t
        if U >= 1025:
            return True
    return False

def affine(n, D):
    return min(tuple(sorted(u*(x-y) % n for x in D))
               for u in range(1,n) if gcd(n,u) == 1 for y in D)

def sign(r):
    return r if r > (0,0) else (-r[0], -r[1])

def det(u,v):
    return u[0]*v[1]-u[1]*v[0]

def profile(lengths):
    k = len(lengths)
    X = [(j,i) for i,l in enumerate(lengths) for j in range(l)]
    W = {(x-y-z,i-j-h) for x,i in X for y,j in X for z,h in X}
    R = sorted({sign((x-y,i-j)) for (x,i),(y,j) in combinations(W,2)})
    cutoff = (max(x for x,i in R) if k == 1 else
              max(abs(det(u,v)) for u,v in combinations(R,2)))
    assert cutoff <= 3**k*(10-k)

    def geometry(n,s,a):
        return tuple((x*s+i*a) % n for x,i in X)

    # These are upper-certificate targets, not a modulus cutoff for source
    # models. Full cycles or extra overlaps in a target are harmless.
    targets = []
    for n in range(10,73):
        for s in range(1,n):
            if n % s or n//s < max(lengths):
                continue
            for a in (range(n) if k == 2 else (0,)):
                if gcd(n,s,a) != 1:
                    continue
                D = geometry(n,s,a)
                if len(set(D)) == 10:
                    targets.append((n,s,a,D))

    lines = defaultdict(set)
    if k == 2:
        for x,i in R:
            m = gcd(x,i)
            lines[x//m,i//m].add(m)
    lower = [((0,0),0)]
    for u, scalars in lines.items():
        orders = {h for m in scalars for h in range(1,m+1) if m % h == 0}
        for h in sorted({gcd(*(m for m in scalars if m % e == 0)) for e in orders}):
            def killed(x,i):
                return det((x,i),u) == 0 and gcd(x,i) % h == 0
            if any(killed(x-y,i-j) for (x,i),(y,j) in combinations(X,2)):
                continue
            if sum(any(killed(x+1-y,i-j) for y,j in X) for x,i in X) != 10-k:
                continue
            lower.append((u,h))

    unresolved, lower_ns = [], Counter()
    for (x,i),h in lower:
        for n,s,a,D in targets:
            if (h*(x*s+i*a)) % n == 0 and basis(n,D):
                lower_ns[n] += 1
                break
        else:
            unresolved.append(("lower",(x,i),h))

    seen, methods = set(), Counter()
    for n,s,a,D in targets:
        if n > cutoff:
            break
        if sum((x+s) % n in D for x in D) != 10-k:
            continue
        eq = tuple(j for j,(x,i) in enumerate(R) if (x*s+i*a) % n == 0)
        if not eq or eq in seen:
            continue
        if k == 2 and not any(det(R[eq[0]],R[j]) for j in eq[1:]):
            continue
        seen.add(eq)
        if not passes_anchor(n,D):
            methods["anchor"] += 1
        elif basis(n,affine(n,D)):
            methods["verified basis"] += 1
        else:
            unresolved.append(("full",n,s,a))
    print(lengths, "det cutoff", cutoff, "lower strata", len(lower),
          "lower target orders", dict(sorted(lower_ns.items())),
          "full strata", len(seen), dict(methods),
          "unresolved", unresolved, flush=True)

for L in [(10,)] + [(10-i,i) for i in range(1,6)]:
    profile(L)
print("distinct verified basis certificates", len(certs),
      "total ten-column ranks checked", sum(n for n,D in certs))
if certs:
    n,D = max(certs)
    print("largest certified target example: n,D,columns in residue order",
          n,D,certs[n,D])
```
