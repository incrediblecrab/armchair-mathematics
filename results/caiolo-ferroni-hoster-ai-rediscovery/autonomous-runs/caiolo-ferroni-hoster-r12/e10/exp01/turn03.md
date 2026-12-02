```python
from itertools import combinations, product
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, factorial

# Extend the same two excess-rank families. Compress lower intervals by
# core-flat orbit and evaluate A^{-1}Z directly in the gamma basis.
edges = list(combinations(range(4), 2))
graphic = {0: 0, 63: 4, **{1 << i: 1 for i in range(6)}}
for V in combinations(range(4), 3):
    graphic[sum(1 << edges.index(e) for e in combinations(V, 2))] = 2
for i, j in combinations(range(6), 2):
    if set(edges[i]).isdisjoint(edges[j]):
        graphic[(1 << i) | (1 << j)] = 3
line = {0: 0, 1: 1, 2: 1, 4: 1, 8: 1, 15: 2}
shape = {a | (b << 6): (u, v) for a, u in graphic.items() for b, v in line.items()}
grades = {a: (0, 1, 2, 2, 3)[a[0]] + a[1] for a in shape.values()}
cod = {a: 5-grades[u] for a,u in shape.items()}
top = (4, 2)
down = {}
for a, u in shape.items():
    c = Counter(v for b,v in shape.items() if b & a == b)
    assert down.setdefault(u, c) == c
assert len(shape) == 90

@cache
def ones(n):
    return tuple((-1)**i * comb(n-i, i) for i in range(n//2+1))

@cache
def level(u, m, t):
    z = [0]*(t//2+1)
    for v, c in down[u].items():
        l = t-grades[v]
        if 0 <= l <= m:
            w = c*comb(m, l)
            for i, a in enumerate(aug(v, l, t)):
                z[i] += w*a
    return tuple(z)

def combine(u, m, j, chow):
    z = [0]*((j-chow)//2+1)
    for t in range(j):
        gap = j-t
        kernel = ones(gap-chow)
        for i, v in enumerate(level(u, m, t)):
            v = v if gap % 2 else -v
            for h, w in enumerate(kernel):
                z[i+h] += v*w
    return tuple(z)

@cache
def aug(u, m, j):
    return combine(u, m, j, 0) if j else (1,)

coats = [a for a in shape if cod[a] == 1]
kinds = [(2,2), (4,1), (3,2)]  # triangle, line point, perfect matching
assert all((cod[a & b] >= 3) == (a != b and shape[a] == shape[b] == kinds[2])
           for a in coats for b in coats)

@cache
def pure_profiles(s):
    pure = [a for a in shape if 1 <= cod[a] <= s]
    counts = Counter()
    def visit(rest, selected, allowed, pairs):
        active = Counter(map(shape.get, allowed))
        counts[tuple(sorted(shape[a] for a in selected)),
               tuple(active[u] for u in kinds), pairs] += 1
        for i, a in enumerate(rest):
            visit([b for b in rest[i+1:] if cod[a & b] >= s+2],
                  selected+[a], [b for b in allowed if cod[a & b]+1 >= s+2],
                  pairs and cod[a]+2 >= s+2)
    visit(pure, [], coats if s == 2 else [], s == 2)
    return counts

@cache
def involutions(n):
    return 1 if n < 2 else involutions(n-1) + (n-1)*involutions(n-2)

def family(r, s):
    k = r+s-5
    base = combine(top, k, r, 1)
    types = sorted((u,b) for u in grades for b in range(s+1)
                   if 1 <= 5-grades[u]+b <= s)
    index = {t:i for i,t in enumerate(types)}
    delta = [tuple(a-b for a,b in zip(aug(u,k-j,r-1), level(u,k-j,r-1)))
             for u,j in types]
    profiles = set()
    def store(c):
        profiles.add(tuple(sorted((index[t],n) for t,n in c.items() if n)))
    store({(top,1):1})
    labelled = k
    for (selected, (T,L,P), pairs), ct in pure_profiles(s).items():
        c = Counter((u,0) for u in selected)
        if s == 1:
            store(c)
            labelled += ct
            continue
        for t,l,p in product(range(T+1),range(L+1),range(P+1)):
            # All selected perfect matchings may share one missing coordinate.
            used = t+l+int(p>0)
            if used > k:
                continue
            c1 = c.copy()
            c1.update({(u,1):v for u,v in zip(kinds,(t,l,p)) if v})
            # For any linear objective, only the endpoints in h are needed.
            store(c1)
            if pairs:
                c1[top,2] = (k-used)//2
                store(c1)
            choices = ct*comb(T,t)*comb(L,l)*comb(P,p)
            for q, part in enumerate(((1,), (0,1), (0,1,1), (0,1,3,1))[p]):
                u = t+l+q
                if part and u <= k:
                    labelled += (choices*part*factorial(k)//factorial(k-u)
                                 * (involutions(k-u) if pairs else 1))
    return base, delta, tuple(profiles), labelled

def monomials(t, d):
    a,b = t.as_integer_ratio()
    return tuple(a**i*b**(d-i) for i in range(d+1))

def dot(g, v):
    return sum(a*b for a,b in zip(g,v))

def bound(F, v, sign):
    g,D,C,_ = F
    weights = [sign*dot(d,v) for d in D]
    return sign*dot(g,v) + min(sum(weights[i]*n for i,n in c) for c in C)

def separate(r, Fs):
    d = (r-1)//2
    constant = [bound(F, (1,)+(0,)*d, 1) for F in Fs]
    leading = [bound(F, (0,)*d+(1,), 1) for F in Fs]
    assert min(constant+leading) > 0
    grid = sorted({-Fraction(j,8)*Fraction(2)**e for e in range(-r-6,16)
                   for j in range(8,16)}, reverse=True)
    groups = []
    for z in grid:
        v = monomials(z,d)
        w = dot(Fs[0][0], v)
        if w == 0:
            continue
        sign = 1 if w > 0 else -1
        if not groups or groups[-1][0] != sign:
            groups.append((sign,[]))
        groups[-1][1].append((z,v))
    if len(groups) != d+1 or groups[0][0] != 1:
        return None, ("baseline grid", len(groups), d)
    sep, minima = [], []
    for i, (sign, points) in enumerate(groups[1:-1], 1):
        assert sign == (-1)**i
        for j in sorted(range(len(points)), key=lambda j: abs(2*j-len(points)+1)):
            z,v = points[j]
            m = [bound(F,v,sign) for F in Fs]
            if min(m) > 0:
                sep.append(z)
                minima.append(m)
                break
        else:
            return None, ("packing bound", i, str(points[0][0]), str(points[-1][0]))
    return sep, (constant, leading, minima)

known = {7:(19,3047003), 9:(21,75881313), 11:(23,2003713315)}
total = 0
for r in range(6,46):
    Fs = [family(r,s) for s in (1,2)]
    sizes = tuple(F[3] for F in Fs)
    if r in known:
        assert sizes == known[r]
    sep, data = separate(r,Fs)
    print("r", r, "packing extrema profiles", [len(F[2]) for F in Fs],
          "separators", None if sep is None else len(sep),
          "passed" if sep is not None else data, flush=True)
    if sep is None:
        break
    total += sum(sizes)
    if r in (12,25,45):
        print("labelled", sizes, "endpoint minima", data[:2],
              "separators from zero", list(map(str,sep)), flush=True)
else:
    print("complete: 80 seeds, labelled packings total =", total, flush=True)
```
