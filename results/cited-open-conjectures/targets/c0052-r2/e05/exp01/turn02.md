```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
import sympy as S

# Keep the failing final block r=3. For every ordered prefix of odd size
# p=5,...,17, test the quartic row i=(p-5)/2, including every group weight.
# The output has y+z=8 in exponent notation. In a block insertion this sum
# increases by 2a, so discarding terms above 8 is exact at every stage.
@cache
def cycle(d, k):
    if 2*k > d:
        return 0, 0
    h = comb(d-k-1, k-1) if k else 0
    return comb(d-k, k) + h, h

@cache
def step(l, r):
    x, y, z = l
    out = []
    for a in range(min(r, (8-y-z)//2, (r+x)//2)+1):
        A, U = cycle(r+x, a)
        for b in range(max(0, r-a-(r+z)//2), min(r-a, (r+y)//2)+1):
            c = r-a-b
            B, V = cycle(r+y, b)
            C, W = cycle(r+z, c)
            w, rem = divmod(x*U*B*C + y*A*V*C + z*A*B*W, r)
            assert rem == 0
            if w:
                out.append(((x+r-2*a, y+r-2*b, z+r-2*c), w))
    return tuple(out)

@cache
def last(l):
    return tuple((y//2, w) for (x,y,z),w in step(l,3) if y+z == 8)

def sturm(P):
    t = S.Symbol('t')
    q = S.Poly.from_list(P[::-1], t, domain=S.ZZ).sqf_part()
    chain = q.sturm()
    def V(seq):
        signs = [S.sign(c) for c in seq if c]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return q.degree(), (V([f.LC()*(-1)**f.degree() for f in chain]),
                        V([f.eval(0) for f in chain]), V([f.LC() for f in chain]))

counts = Counter()
extrema = {}
def record(key, value, data):
    if key not in extrema:
        extrema[key] = [(value, data), (value, data)]
    else:
        pair = extrema[key]
        if value < pair[0][0]:
            pair[0] = (value, data)
        if value > pair[1][0]:
            pair[1] = (value, data)

def inspect(prefix, f, p):
    i = (p-5)//2
    raw = {}
    for l, w in f.items():
        for j, k in last(l):
            if l[0] not in raw:
                raw[l[0]] = [0]*5
            raw[l[0]][j] += w*k
    G = {}
    for x, row in raw.items():
        assert row == row[::-1]
        a, b = row[0], row[1]-4*row[0]
        G[x] = (a, b, row[2]-6*a-2*b)
    A, B, C = map(sum, zip(*G.values()))
    P = (A, 4*A+B, 6*A+2*B+C, 4*A+B, A)
    D = B*B-4*A*C
    counts[p, "rows"] += 1
    if min(A,B,C,D) <= 0:
        qdeg, vs = sturm(P)
        print("Exceptional actual sum:", prefix+(3,), i, P, qdeg, vs, flush=True)
        if vs[0]-vs[2] < qdeg:
            raise SystemExit
    else:
        counts[p, "four simple negative actual roots"] += 1
    if all(min(a,b,c) >= 0 and b*b >= 4*a*c for a,b,c in G.values()):
        counts[p, "all groups nonpositively rooted"] += 1
    high = max(G)
    assert high == p-1 and G[high][:2] == (0,0) and G[high][2] > 0
    w = G[high][2]
    # The double zero forces a common quadratic separator to be 0;
    # any full quadratic with two strictly negative zeros rules it out.
    if any(min(a,b,c) > 0 and b*b >= 4*a*c for a,b,c in G.values()):
        counts[p, "certified separator failure"] += 1
    # Scale just the highest-x group by lambda, keeping all other groups
    # at their true weights. The gamma discriminant first vanishes here.
    threshold = Fraction(D + 4*A*w, 4*A*w)
    data = (prefix+(3,), i, sorted(G.items()), P)
    record(p, threshold, data)
    if p == 17 and sorted(prefix) == [1,2,3,4,7]:
        counts[p, "fixed-multiset permutations"] += 1
        record("permutations", threshold, data)

def visit(prefix, f, p):
    if p >= 5 and p % 2:
        inspect(prefix, f, p)
    for r in range(1, 18-p):
        nxt = {}
        for l, w in f.items():
            for e, k in step(l,r):
                nxt[e] = nxt.get(e,0) + w*k
        visit(prefix+(r,), nxt, p+r)

visit((), {(1,0,0):1}, 0)
for p in range(5,18,2):
    lo, hi = extrema[p]
    print("prefix size", p, {k:v for (n,k),v in counts.items() if n==p},
          "threshold range", str(lo[0]), str(hi[0]), "minimizer", lo[1][0])
for label, entry in [
    ("global minimum", min((extrema[p][0] for p in range(5,18,2)), key=lambda a:a[0])),
    ("permutation minimum", extrema["permutations"][0]),
    ("permutation maximum", extrema["permutations"][1])]:
    threshold, data = entry
    print(label, "lambda* =", threshold,
          "(profile, i, ascending gamma groups by x, ascending P) =", data,
          "actual square-free degree and Sturm variations =", sturm(data[-1]))
```
