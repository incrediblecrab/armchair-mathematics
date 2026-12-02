```python
from math import comb, factorial
from functools import cache
from fractions import Fraction as Q

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def pinned(r, ell, bits):
    # Insert each successive internal minimum by its relative rank q.
    # State: ranks of the marked and last minima, and whether the last
    # comparison was an ascent. Pack the ascent counts in base 2^bits.
    s = r-1
    state = {int(ell == 1): ([0, 1], [0, 0])}
    for l in range(1, s):
        new = {}
        for a, (no, yes) in state.items():
            below = 0
            above = sum(no) + sum(yes)
            for q in range(1, l+2):
                mark = q if l+1 == ell else a + int(q <= a)
                if mark not in new:
                    new[mark] = ([0]*(l+2), [0]*(l+2))
                x, y = new[mark]
                x[q] += above
                y[q] += below << bits
                if q <= l:
                    below += no[q]
                    above -= no[q] + yes[q]
        state = new
    N = s + int(ell != 0)
    last = [0]*(N+1)
    for a, (no, yes) in state.items():
        for b in range(1, s+1):
            w = no[b] + yes[b]
            if not ell:
                last[b] += w
            else:
                # The unused member of the doubled layer has absolute
                # label u>a. It shifts the last minimum up iff u<=b.
                shift = max(0, b-a)
                last[b+1] += 2*shift*w
                last[b] += 2*(N-a-shift)*w
    acc = 0
    out = [0]*(N+1)
    for t in range(N-1, -1, -1):
        acc += last[t+1]
        out[t] = acc
    return out

@cache
def eul(n):
    if n <= 1:
        return (1,)
    p = eul(n-1)
    return tuple((i+1)*(p[i] if i < len(p) else 0)
                 + (n-i)*(p[i-1] if i else 0) for i in range(n))

def aug_gamma(n):
    p = [1]+[0]*n
    for i in range(1, n+1):
        for j, v in enumerate(eul(i)):
            p[j+1] += C(n, i)*v
    g = []
    for j in range(n//2+1):
        v = p[j]
        g.append(v)
        for i in range(n-2*j+1):
            p[j+i] -= C(n-2*j, i)*v
    assert not any(p)
    return g

def val(p, a, b):
    # b^deg p * p(-a/b), exactly.
    v, scale = 0, 1
    for c in reversed(p):
        v = -a*v + scale*c
        scale *= b
    return v

def isolate(p, r):
    # A sign-changing rational grid accounts for every root by degree.
    B = 1 << (180+r)
    for subdiv in (8, 24, 96):
        grid = [0] + sorted({(u*B << max(h, 0))//(subdiv << max(-h, 0))
                              for h in range(-2*r, 2*r.bit_length()+2)
                              for u in range(subdiv, 2*subdiv)})
        prev, ps = 0, 1
        boxes = []
        for x in grid[1:]:
            v = val(p, x, B)
            sg = (v > 0) - (v < 0)
            if sg == 0:
                boxes.append((x, x))
            elif ps and sg != ps:
                boxes.append((prev, x))
            prev, ps = x, sg
        if len(boxes) == len(p)-1:
            break
    assert len(boxes) == len(p)-1, (r, len(boxes))
    out = []
    for a, b in boxes:
        pos = val(p, a, B) > 0
        while b-a > 1:
            h = (a+b)//2
            v = val(p, h, B)
            if not v:
                a = b = h
            elif (v > 0) == pos:
                a = h
            else:
                b = h
        out.append((a, b, B))
    return out

def bounds(p, box, j):
    a, b, B = box
    L = U = p[-1]*B
    for c in p[-2::-1]:
        low = -U*(b if U >= 0 else a)
        high = -L*(a if L >= 0 else b)
        L = c*B + low//B
        U = c*B - ((-high)//B)
    return (-U, -L) if j % 2 else (L, U)

def weighted(vals, m):
    N = len(vals)-1
    return sum(C(m+N-t-1, N-t)*v for t, v in enumerate(vals))

for r in range(5, 53):
    d = (r-1)//2
    # Includes the binomial multiplicities used when grouping layers.
    bits = factorial(r+2).bit_length()+r+4
    mask = (1 << bits)-1
    def unpack(x):
        return tuple((x >> (j*bits)) & mask for j in range(d+1))
    layers = [pinned(r, ell, bits) for ell in range(r)]
    groups = {0: layers[0]}
    for c in range(2, r+1):
        groups[c] = [sum(C(ell-1, c-2)*layers[ell][t] for ell in range(c-1, r))
                     for t in range(r+1)]
    groups = {c: [unpack(x) for x in rows] for c, rows in groups.items()}
    if r == 5:
        for c, expected in [(2, (15, 256, 155)), (5, (34, 537, 307))]:
            n = 8
            ordinary = C(n,r-1)-c*C(n-c,r-c)-C(n-c,r-1-c)
            got = tuple(Q(ordinary*weighted(x,n-r+1),C(n,r-1))
                        + Q(C(n-c,r-c)*weighted(y,n-r),2*C(r,c)*C(n,r))
                        for x,y in zip(zip(*groups[0]),zip(*groups[c])))
            assert got == expected, (got, expected)
    boxes = isolate(aug_gamma(r-2), r)[:d-1]
    failures = [[], [], []]
    actual = []
    for j, box in enumerate(boxes, 1):
        intervals = {c: [bounds(p, box, j) for p in rows] for c, rows in groups.items()}
        for c, terms in intervals.items():
            lo, hi = zip(*terms)
            sums = 0
            for t, v in enumerate(lo):
                sums += v
                if sums <= 0:
                    failures[0].append((j, c, t))
                    break
            else:
                continue
            N = len(lo)-1
            if all(sum(C(N-t+1,i+1)*v for t,v in enumerate(lo)) > 0
                   for i in range(N+1)):
                continue
            failures[1].append((j,c))
            for m in (2, 4, 16, 128, 4096):
                if weighted(hi,m) >= 0:
                    continue
                failures[2].append((j,c,m))
                if c:
                    n = r+m
                    ordinary = C(n,r-1)-c*C(n-c,r-c)-C(n-c,r-1-c)
                    upper = (Q(ordinary*weighted([v for _,v in intervals[0]],m+1),C(n,r-1))
                             + Q(C(n-c,r-c)*weighted(hi,m),2*C(r,c)*C(n,r)))
                    if upper < 0:
                        actual.append((j,c,n))
                break
    print("r",r,"augEuler(r-2) nodes; grouped prefix/Newton/finite wrong-sign counts",
          [len(v) for v in failures],"first", [v[:1] for v in failures],
          "actual one-circuit wrong signs",actual[:2],flush=True)
```
