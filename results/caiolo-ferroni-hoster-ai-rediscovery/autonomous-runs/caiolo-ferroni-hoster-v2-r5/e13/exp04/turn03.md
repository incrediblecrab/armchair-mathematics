```python
from functools import cache
from math import comb
import sympy as sp

t = sp.Symbol("t")
Q = sp.Rational
y = 1 << 80

def submasks(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def mask(points):
    return sum(1 << (i-1) for i in points)

pappus_lines = {mask(map(int, s)) for s in
                ("123", "456", "157", "247", "168", "348", "269", "359", "789")}
vamos_pairs = [3 << (2*i) for i in range(4)]
vamos_planes = {a | b for i, a in enumerate(vamos_pairs) for b in vamos_pairs[i+1:]}
vamos_planes.remove(vamos_pairs[2] | vamos_pairs[3])

def attachment_rows(name, n, r, special):
    q = 11 - r
    N = 1 << n
    pc = [i.bit_count() for i in range(N)]
    rank = [min(r, pc[i]) - int(i in special) for i in range(N)]
    flats = [f for f in range(N) if all(rank[f | (1 << i)] > rank[f]
                                        for i in range(n) if not (f >> i & 1))]
    above = {f: [g for g in flats if f & g == f] for f in flats}
    negB = [-(-1)**d * ((y**(d+1)-1)//(y-1)) for d in range(12)]
    choose = [[comb(i,j) for j in range(i+1)] for i in range(12)]

    @cache
    def top(f, T, k):
        # Contract core flat f; retain triangles at T and k separate coloops.
        h = r - rank[f] + pc[T] + k
        if not h:
            return 1
        sums = [0] * (h+1)
        for g in above[f]:
            U = T & ~g
            b = k + pc[T & g]
            # At a mark in g: both private points contracted, or neither
            # (one residual coloop). Outside g: retain the triangle, or
            # contract exactly one of the two private points.
            for S in submasks(U):
                w = 1 << (pc[U] - pc[S])
                d0 = h - (r - rank[g] + pc[S])
                for j in range(min(b, d0-1)+1):
                    sums[d0-j] += w * choose[b][j] * top(g, S, j)
        return (-y)**h + sum(negB[d] * sums[d] for d in range(1, h+1))

    # Every corner has <=25 labels. By the minimum-label chain formula,
    # H*(1) <= 2^10 * 25^11, so no digit carries at the packing base y.
    assert 2**10 * 25**11 < y
    corners = {}
    for T in range(N):
        if pc[T] > q:
            continue
        z = top(0, T, q-pc[T])
        H = []
        for i in range(11):
            z, digit = divmod(z, y)
            H.append(digit)
        assert not z and H == H[::-1]
        g = []
        for i in range(6):
            g.append(H[i])
            for j in range(11-2*i):
                H[i+j] -= g[-1]*comb(10-2*i, j)
        assert not any(H)
        corners[T] = tuple(g)
    rows = dict(corners)
    for i in range(n):
        for S in rows:
            if S >> i & 1:
                rows[S] = tuple(a-b for a,b in zip(rows[S], rows[S ^ (1 << i)]))
    print(name, "shifted rows / distinct", len(rows), len(set(rows.values())),
          "empty row", rows[0], flush=True)
    top.cache_clear()
    return rows

V = attachment_rows("Vamos q=7", 8, 4, vamos_planes)
P = attachment_rows("Pappus q=8", 9, 3, pappus_lines)
rows = set(V.values()) | set(P.values())
assert len(V) + len(P) == 766
isolations = []
for g in rows:
    assert min(g[0], g[5]) > 0
    z = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ).intervals(eps=Q(1, 10**7))
    assert len(z) == 5 and all(b < 0 and m == 1 for (a,b),m in z)
    isolations.append(z)
attach_bounds = [(max(z[j-1][0][1] for z in isolations),
                  min(z[j][0][0] for z in isolations)) for j in (3,4)]
print("attachment gap bounds", attach_bounds)
previous = [
    [(Q(-71,520), Q(-31,1192)), (Q(-40,1677), Q(-1,1053))],
    [(Q(-555,5123), Q(-25,954)), (Q(-166,9629), Q(-1,1031))],
    [(Q(-308,2045), Q(-87,2891)), (Q(-244,8539), Q(-1,693))],
]
pool = previous + [attach_bounds]
print("spikes + rigidity + cographic + attachments pooled gap bounds",
      [(max(p[i][0] for p in pool), min(p[i][1] for p in pool)) for i in range(2)])
print("attachment minima s*b^5*G(-1/b) at the logged theta cuts",
      [min((-1)**j * sum(v*(-1)**i*b**(5-i) for i,v in enumerate(g)) for g in rows)
       for j,b in enumerate((1,2,10,59))])
```
