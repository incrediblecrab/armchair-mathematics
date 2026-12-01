```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
import sympy as sp

# Quotient by ker(pi): encode (b,q) as 16*b+q. Bit v indicates vector v.
bit = [1 << v for v in range(128)]
orth = [sum(bit[v] for v in range(128) if (v & n).bit_count() % 2 == 0)
        for n in range(128)]

def subsets(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def base_lattice():
    spaces, covers = [], []
    previous = {}
    for d in range(8):
        level, down = [], []
        for piv in combinations(range(7), d):
            pm = sum(1 << p for p in piv)
            normals = [orth[s] for s in subsets(pm) if s]
            choices = [[(1 << p) | s for s in subsets(((1 << p) - 1) & ~pm)]
                       for p in piv]
            for rows in product(*choices):
                vs = [0]
                for a in rows:
                    vs += [v ^ a for v in vs]
                P = sum(bit[v] for v in vs)
                level.append(P)
                down.append(tuple(previous[P & h] for h in normals))
        spaces.append(level)
        covers.append(down)
        previous = {P: i for i, P in enumerate(level)}
        assert len(previous) == len(level)
    assert list(map(len, spaces)) == [1, 127, 2667, 11811, 11811, 2667, 127, 1]
    return spaces, covers

spaces, covers = base_lattice()

def orbit_reps():
    maps = []
    for a, b, c in product(range(1,8), repeat=3):
        im = [0, a, b, a^b, c, a^c, b^c, a^b^c]
        if len(set(im)) == 8:
            maps.append(im)
    assert len(maps) == 168
    seen, ans = set(), {}
    for m in range(256):
        if m not in seen:
            orbit = {sum(1 << im[i] for i in range(8) if m >> i & 1)
                     for im in maps}
            seen.update(orbit)
            ans[m] = len(orbit)
    assert len(seen) == 256
    return ans

orbits = orbit_reps()
order = [0, 255] + [m for m in orbits if m not in (0,255)]
print("GL(3,2) representatives and multiplicities:", orbits, flush=True)

def model(mask):
    switched = lambda b: (mask >> b) & 1
    kernel_full = bool(switched(0))
    thin = (1,) if kernel_full else (2,4,8)
    full = sum(bit[v] for v in range(1,128)
               if ((v % 16 != 1) if switched(v//16) else (v % 16 == 1)))
    thinpts = [sum(bit[v] for i,v in enumerate(thin) if C >> i & 1)
               for C in range(1 << len(thin))]
    assert not full & thinpts[-1]
    dims, marks, generates, hasfiber, below = [], [], [], [], []
    previous = []
    for d in range(8):
        classes, ids = {}, []
        for P, children in zip(spaces[d], covers[d]):
            if d <= 1:
                key = (bool(P & full), P & thinpts[-1])
            else:
                key = tuple(sorted(previous[i] for i in children))
            if key not in classes:
                u = classes[key] = len(dims)
                dims.append(d)
                E = sum(1 << i for i,v in enumerate(thin) if P & bit[v])
                marks.append(E)
                full_here = P & full
                hasfiber.append(bool(full_here) or kernel_full)
                hypers = [spaces[d-1][i] for i in children]
                generates.append(tuple(C for C in subsets(E)
                                       if all((full_here | thinpts[C]) & ~h
                                              for h in hypers)))
                # Each projected subspace of codimension k is in 2^k-1
                # hyperplanes. Signatures preserve these incidence counts.
                immediate = Counter(previous[i] for i in children)
                counts = Counter(immediate)
                for w, n in immediate.items():
                    for v, a in below[w]:
                        counts[v] += n*a
                row = []
                for v, n in counts.items():
                    q, rem = divmod(n, (1 << (d-dims[v]))-1)
                    assert rem == 0
                    row.append((v,q))
                below.append(row)
            ids.append(classes[key])
        previous = ids
    return dims, marks, generates, hasfiber, below

@cache
def gaussian(n,k):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1,k-1) + (1 << k)*gaussian(n-1,k)

# Coefficient packing is exact: by Theorem 4.9 and the matroid R-labeling,
# each maximal flag contributes coefficients <= 2^13. There are fewer than
# 2^91 complete binary subspace flags at rank <=13.
X = 1 << 128
geom = [(X**(k+1)-1)//(X-1) for k in range(14)]
negA = [(-1)**(k+1)*geom[k] for k in range(14)]
V = [(-X)**k for k in range(14)]

def invert(data, requested):
    dims, marks, generates, hasfiber, below = data
    M = max(requested)
    F = [[{} for j in range(M+1)] for u in dims]

    @cache
    def weight(u, A, j, k):
        # Inside a parent with j-dimensional kernel, take a k-dimensional
        # subkernel. On each independent thin point in A, choose a lift.
        if j == k:
            return F[u][k].get(A,0)
        h = j-k
        a = A.bit_count()
        return (gaussian(j,k) << (h*(dims[u]-a))) * sum(
            ((1 << h)-1)**(a-D.bit_count()) * F[u][k].get(D,0)
            for D in subsets(A))

    @cache
    def contribution(u, A, dimdiff, j):
        # Strict subflats only: same projection requires a smaller kernel.
        return sum(negA[dimdiff+j-k]*weight(u,A,j,k)
                   for k in range(j + int(dimdiff != 0)))

    for u, d in enumerate(dims):
        for j in range(M+1):
            if j and not hasfiber[u]:
                continue
            for C in generates[u]:
                if d+j == 0:
                    F[u][j][C] = 1
                    continue
                F[u][j][C] = (
                    contribution(u,C,0,j) +
                    sum(n*contribution(v,C & marks[v],d-dims[v],j)
                        for v,n in below[u]))
    top = len(dims)-1
    out = {}
    for j in requested:
        r = 7+j
        # F=A^{-1}, H*=F V, from Propositions 4.6 and 4.7.
        packed = sum(n*V[r-dims[v]-k]*weight(v,marks[v],j,k)
                     for v,n in below[top]+[(top,1)] for k in range(j+1))
        assert 0 < packed < X**r
        H = tuple((packed >> (128*i)) & (X-1) for i in range(r))
        assert H == H[::-1] and H[0] > 0
        G = []
        for i in range((r-1)//2+1):
            G.append(H[i]-sum(a*comb(r-1-2*k,i-k) for k,a in enumerate(G)))
        assert all(H[i] == sum(a*comb(r-1-2*k,i-k) for k,a in enumerate(G)
                               if 0 <= i-k <= r-1-2*k) for i in range(r))
        out[r] = (H,tuple(G))
    contribution.cache_clear()
    weight.cache_clear()
    return out

t = sp.symbols("t")
cut = -sp.Rational(13,128)
def certificate(coeff):
    p = sp.Poly.from_list(list(reversed(coeff)), t, domain=sp.QQ)
    sq = p.sqf_part()
    chain = sq.sturm()
    def variations(at):
        vals = [((-1)**s.degree()*s.LC() if at == -sp.oo else
                 s.LC() if at == sp.oo else s.eval(at)) for s in chain]
        signs = [1 if v > 0 else -1 for v in vals if v]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return sq.degree(), tuple(variations(a) for a in (-sp.oo,cut,0,sp.oo)), p.eval(cut)==0

models, stats = {}, {}
for requested in [(2,), (4,6)]:
    for m in order:
        if m not in models:
            models[m] = model(m)
        for r,(H,G) in invert(models[m],requested).items():
            degree, v, oncut = certificate(G)
            neg = v[0]-v[2]
            belowcut = v[0]-v[1]-int(oncut)
            stats.setdefault(r,Counter())[(degree,neg,belowcut,oncut)] += orbits[m]
            print("r",r,"mask",m,"orbit",orbits[m],"sqdeg",degree,
                  "V(-inf,cut,0,+inf)",v,"oncut",oncut,
                  "G",G if m in (0,255) or neg != degree else "pass",flush=True)
            if neg != degree:
                print("CANDIDATE B =", [b for b in range(8) if m>>b & 1],
                      "H ascending =", H, "H Sturm =", certificate(H), flush=True)
                raise SystemExit
            if r == 9 and m in (0,255):
                assert not oncut and belowcut == (2 if m == 0 else 4)
    print("labeled counts (sqdeg,negative,strictly below cut,on cut):",
          {r:dict(c) for r,c in stats.items()}, flush=True)
```
