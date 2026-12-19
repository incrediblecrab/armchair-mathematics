```python
from functools import cache
from itertools import product
from math import comb

@cache
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

@cache
def L(n, j):
    return sum(C(n, i) for i in range(min(n, j) + 1))

def katona(m, t):
    spare = (m - t) % 2
    return (1 << spare) * L(m - spare, (m - spare - t) // 2)

def benchmark(n, p, q):
    vals = [(katona(a, p) * katona(n-a, q), a) for a in range(p, n-q+1)]
    B = max(v for v, a in vals)
    return B, [a for v, a in vals if v == B]

def orbits(c, u, v, k, l):
    for d in range(1, min(c, 2) + 1):
        x, y = 1, 1 << (d-1)
        z = c-d
        for ey, fx in product(range(d), repeat=2):
            for i in range(max(0, k-u-ey), min(z, k-ey)+1):
                e = (((1 << i)-1) << d) | (ey*y)
                for j in range(max(0, l-v-fx), min(z, l-fx)+1):
                    for h in range(max(0, i+j-z), min(i, j)+1):
                        f = ((((1 << h)-1) | (((1 << (j-h))-1) << i)) << d) | (fx*x)
                        yield x, y, e, f

def counter(c, u, v, k, l):
    full = (1 << c)-1

    @cache
    def weights(side, kind, trace_size):
        w, radius = (u, k) if side == 0 else (v, l)
        def entry(r):
            j = radius - (r if side == 0 else c-r)
            if kind == 0: return L(w, j-1)
            if kind == 1: return C(w, j)
            if kind == 2: return -C(w-radius+trace_size, j)
            return 1
        return tuple(entry(r) for r in range(c+1))

    @cache
    def contraction(i, j, se, sf, ones, zeros):
        a, b = weights(0, i, se), weights(1, j, sf)
        free = c-ones-zeros
        return sum(C(free, r-ones)*a[r]*b[r] for r in range(ones, c-zeros+1))

    def count(x, y, e, f):
        # Each tuple specifies forced-in and forced-out bits of the hole trace R.
        left = ((0, 0), (x, 0), (x, e), (e, full^e))
        right = ((0, 0), (0, y), (f, y), (full^f, f))
        se, sf = e.bit_count(), f.bit_count()
        total = 0
        for i, (a, b) in enumerate(left):
            for j, (s, t) in enumerate(right):
                inside, outside = a | s, b | t
                if not inside & outside:
                    total += contraction(i, j, se if i==2 else 0, sf if j==2 else 0,
                                         inside.bit_count(), outside.bit_count())
        return total
    return count

def direct(c, u, v, k, l, x, y, e, f):
    shared = (1 << c)-1
    A = (1 << (c+u))-1
    B = shared | (((1 << v)-1) << (c+u))
    E = e | (((1 << (k-e.bit_count()))-1) << c)
    G = f | (((1 << (l-f.bit_count()))-1) << (c+u))
    def accept(h, r, center, exc):
        return h.bit_count() < r or (h.bit_count() == r and
                    (h == exc or (bool(h & center) and bool(h & exc))))
    fam = [s for s in range(1 << (c+u+v))
           if accept(A & ~s, k, x, E) and accept(B & s, l, y, G)]
    p, q = c+u-2*k+1, c+v-2*l+1
    assert all((s&t).bit_count() >= p and (s|t).bit_count() <= c+u+v-q
               for s in fam for t in fam)
    return len(fam)

checked = 0
for c in range(1, 5):
    u, v, k, l = 5-c, 7-c, 2, 3
    count = counter(c, u, v, k, l)
    for args in orbits(c, u, v, k, l):
        assert count(*args) == direct(c, u, v, k, l, *args)
        checked += 1
print("Small direct Boolean-cube and all-pairs checks:", checked)

n, p, q = 27, 2, 2
B, splits = benchmark(n, p, q)
print("n,p,q:", (n,p,q), "product count:", B, "optimal first-block sizes:", splits)
best, matches = {}, []
tested = wins = ties = 0
for k in range(2, (n-p+1)//2+1):
    for l in range(k, (n-q+1)//2+1):
        a, b = p+2*k-1, q+2*l-1
        c = a+b-n
        if not 1 <= c <= min(a,b,k+l):
            continue
        u, v = a-c, b-c
        count = counter(c, u, v, k, l)
        for x, y, e, f in orbits(c, u, v, k, l):
            N = count(x,y,e,f)
            rec = (N-B, N, (k,l,c,u,v,x,y,e,f))
            tested += 1
            wins += N > B
            ties += N == B
            if c not in best or rec[0] > best[c][0]:
                best[c] = rec
            if N == 19477916:
                matches.append(rec[2])
print("Orbit cases, wins, ties:", tested, wins, ties)
print("Best per overlap, ranked by N-B; witness=(k,l,c,u,v,xmask,ymask,Emask,Gmask)")
for rec in sorted(best.values(), reverse=True):
    print(rec)
print("Supplied cardinality recovered in", len(matches), "orbits; first witnesses:", matches[:5])
```
