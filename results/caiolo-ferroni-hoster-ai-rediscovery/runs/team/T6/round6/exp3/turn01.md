```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb
import sympy as sp

x = sp.Symbol("x")
zero = (0, 0, 1)
masks = range(1, 7)  # bits 1, 2, 4: zero, nonzero square, nonsquare

def geometry(q, R):
    squares = {i*i % q for i in range(1, q)}
    ns = next(i for i in range(1, q) if i not in squares)
    minus = 1 if q-1 in squares else -1
    line = [(q**j-1)//(q-1) for j in range(R+1)]
    # Projective norm-class counts in the nonsingular quotient, obtained
    # by exact cyclic convolution of the one-coordinate value counts.
    proj = {(0, 1): (0, 0, 0)}
    one = Counter(i*i % q for i in range(q))
    for e, d in ((1, 1), (-1, ns)):
        v = Counter((d*i*i) % q for i in range(q))
        for k in range(1, R+1):
            z, p = v[0]-1, sum(v[a] for a in squares)
            counts = (z, p, q**k-1-z-p)
            assert all(a % (q-1) == 0 for a in counts)
            proj[k, e] = tuple(a//(q-1) for a in counts)
            if k < R:
                w = Counter()
                for a, b in v.items():
                    for c, f in one.items():
                        w[(a+c) % q] += b*f
                v = w
    @cache
    def gaussian(n, j):
        if j == 0 or j == n:
            return 1
        return gaussian(n-1, j-1) + q**j*gaussian(n-1, j)
    adj, jumps, pts = {}, {}, {}
    for n in range(R+1):
        for k in range(n+1):
            for e in ((1, -1) if k else (1,)):
                T = n, k, e
                u = n-k
                z, p, m = proj[k, e]
                pts[T] = (line[u]+q**u*z, q**u*p, q**u*m)
                children = Counter()
                if u:
                    children[n-1, k, e] += q**k*line[u]
                if z:
                    children[n-1, k-2, minus*e] += z
                if p:
                    children[n-1, k-1, e] += p
                if m:
                    children[n-1, k-1, -e] += m
                assert sum(children.values()) == line[n]
                adj[T] = children
                levels = [{T: 1}]
                for j in range(1, n+1):
                    nxt = Counter()
                    for U, a in levels[-1].items():
                        for V, b in adj[U].items():
                            nxt[V] += a*b
                    assert all(v % line[j] == 0 for v in nxt.values())
                    levels.append({V: b//line[j] for V, b in nxt.items()})
                    assert sum(levels[-1].values()) == gaussian(n, j)
                jumps[T] = levels
                if n:
                    L = levels[n-1]
                    assert pts[T] == tuple(L.get(V, 0) for V in
                                            ((1,0,1), (1,1,1), (1,1,-1)))
    return ns, pts, adj, jumps

def chows(pts, adj, jumps, mask):
    count = {T: sum(a for i, a in enumerate(v) if mask & (1 << i))
             for T, v in pts.items()}
    flats = {T for T in count if all(count[U] < count[T] for U in adj[T])}
    F, answers = {zero: [1]}, {}
    for T in jumps:
        n, k, e = T
        if not n or T not in flats:
            continue
        f, correction, reverse_correction = ([0]*(n+1) for _ in range(3))
        for j in range(1, n+1):
            sg = (-1)**j
            for U, mult in jumps[T][j].items():
                if U not in flats:
                    continue
                for i, a in enumerate(F[U]):
                    v = sg*mult*a
                    for h in range(j+1):
                        f[i+h] -= v
                    correction[i+j] += v
                    reverse_correction[i] += v
        F[T] = f
        h = [a+b for a, b in zip(f, correction)]
        assert h[-1] == 0 and [0]+h[:-1] == [a+b for a,b in zip(f, reverse_correction)]
        h = h[:-1]
        assert h == h[::-1]
        if n == k and 5 <= n <= 10:
            residue, g = h[:], []
            for j in range((n-1)//2+1):
                a = residue[j]
                g.append(a)
                for i in range(n-2*j):
                    residue[i+j] -= a*comb(n-1-2*j, i)
            assert not any(residue) and all(a > 0 for a in g)
            answers[n,e] = tuple(h), tuple(g), count[T]
    assert len(answers) == 12
    return answers

@cache
def certificate(coeff):
    p = sp.Poly.from_list(coeff[::-1], gens=x, domain=sp.QQ).sqf_part()
    chain = p.sturm()
    def variations(values):
        signs = [v > 0 for v in values if v != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return (p.degree(),
            variations([(-1)**s.degree()*s.LC() for s in chain]),
            variations([s.TC() for s in chain]),
            variations([s.LC() for s in chain]))

benchmark = Fraction(4*178201367421248714302656*657927732820134002143,
                     24492191457065583830661**2)
results, counts, ratios = {}, Counter(), defaultdict(list)
failures = 0
for q in map(int, sp.primerange(3, 62)):
    ns, pts, adj, jumps = geometry(q, 10)
    grid = {mask: chows(pts, adj, jumps, mask) for mask in masks}
    for mask, family in grid.items():
        swapped = (mask & 1) | ((mask & 2) << 1) | ((mask & 4) >> 1)
        for (r, e), (h, g, npts) in family.items():
            assert (h, g, npts) == grid[swapped][r, e*(-1)**r]
            d = 1 if e == 1 else ns
            key = (r, q, d, mask)
            results[key] = (h, g, npts)
            sq, vm, vz, vp = certificate(g)
            counts[r, (sq, vm, vz, vp)] += 1
            if vm-vz != sq or vz != vp:
                failures += 1
                print("FAIL", key, "points", npts, "H", h, "Gamma", g,
                      "Sturm(H)", certificate(h), flush=True)
            if r in (5, 6):
                a,b,c = g
                ratios[r].append((Fraction(4*a*c, b*b), key))
print("parameter tuples", len(results), "failures", failures)
print("rank, (square-free Gamma degree,V(-inf),V(0),V(+inf)), frequency:")
for item in sorted(counts.items()):
    print(*item)
for r in (5,6):
    rows = ratios[r]
    peak = max(v for v,k in rows)
    keys = [k for v,k in rows if v == peak]
    print("rank", r, "max exact", peak, "floor(1e9 R)", (10**9*peak)//1,
          "ties", keys, "above K7", sum(v > benchmark for v,k in rows))
    print("peak example (H, Gamma, npts)", results[keys[0]])
    print("field : floor(1e6*field max), winning (d,mask)")
    for q in sorted({k[1] for v,k in rows}):
        fmax = max(v for v,k in rows if k[1] == q)
        print(q, (10**6*fmax)//1, [k[2:] for v,k in rows if k[1]==q and v==fmax])
print("q=3 rank=5 d=1 checks (mask, points, Gamma):",
      [(m, results[5,3,1,m][2], results[5,3,1,m][1]) for m in masks])
```
