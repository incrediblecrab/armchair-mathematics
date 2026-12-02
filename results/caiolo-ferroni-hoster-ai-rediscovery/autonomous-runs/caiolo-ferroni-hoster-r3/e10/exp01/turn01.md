```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod

import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

# Colors: 0=empty, 1={0}, 2=A, 3=B, 4=A+B. Positions are binary vectors 1,...,7.
perms = []
for p, q, t in product(range(1, 8), repeat=3):
    if p != q and t not in (p, q, p ^ q):
        perms.append(tuple(((p if i & 1 else 0) ^ (q if i & 2 else 0) ^
                            (t if i & 4 else 0)) - 1 for i in range(1, 8)))
assert len(perms) == 168

owner = {}
reps = []
for c in product(range(5), repeat=7):
    if c in owner:
        continue
    pts = [i for i in range(1, 8) if c[i-1]]
    if not any(p != q and t not in (p, q, p ^ q) for p, q, t in product(pts, repeat=3)):
        continue
    reps.append(c)
    for perm in perms:
        owner[tuple(c[i] for i in perm)] = c
reps.sort(key=lambda c: (not (2 in c and 3 in c), c))
index = {c: i for i, c in enumerate(reps)}
print("spanning labeled, GL-orbits, orbits using both A and B:",
      len(owner), len(reps), sum(2 in c and 3 in c for c in reps), flush=True)

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def compute(a, b):
    n, r = 3 + a, 3 + a + b
    core = (1 << (1 << n)) - 1
    N = len(reps)
    allcases = (1 << N) - 1
    # F* coefficients are bounded by 2^d times the ambient number of maximal
    # flags (Thm 4.9). This bound also covers the unnormalized cover products
    # and the signed partial sums below.
    assert 2**r * (r+1)**2 * prod(2**i-1 for i in range(1, r+1)) < 2**63

    @lru_cache(None)
    def hp(y):
        e, used = [0], 1
        while used != y:
            t = next(bits(y ^ used))
            new = [t ^ u for u in e]
            used |= sum(1 << u for u in new)
            e.extend(new)
        return tuple(sum(1 << u for i, u in enumerate(e) if not ((i & f).bit_count() & 1))
                     for f in range(1, len(e)))

    generators = [[1 << (u ^ (((u >> i) & 1) << j)) for u in range(1 << n)]
                  for i in range(a) for j in range(a) if i != j]

    @lru_cache(None)
    def images(y):
        return tuple(sum(g[u] for u in bits(y)) for g in generators)

    pairrep = {}
    def canon(y, l):
        key = (y, l)
        if key not in pairrep:
            pairrep[key] = key
            stack = [key]
            while stack:
                h, k = stack.pop()
                for z in zip(images(h), images(k)):
                    if z not in pairrep:
                        pairrep[z] = key
                        stack.append(z)
        return pairrep[key]

    # U <= (X+A)+B has S=U intersect B, Y=proj_core U, and L the
    # kernel of Y -> B/S. GL(B) is transitive for each (s=dim S,Y,L).
    levels, covers = [None]*(r+1), [None]*(r+1)
    levels[r] = [(b, core, core)]
    for j in range(r, 0, -1):
        ids, rows, cols, weights = {}, [], [], []
        for i, (s, y, l) in enumerate(levels[j]):
            row = Counter()
            def add(s1, y1, l1, w):
                yy, ll = canon(y1, l1)
                key = (s1, yy, ll)
                row[ids.setdefault(key, len(ids))] += w
            # Hyperplanes containing S.
            for p in hp(y):
                add(s, p, l & p, 1)
            # Other hyperplanes: choose S' < S, then a functional on Y.
            # Its restriction to L is zero or has a specified hyperplane kernel.
            if s:
                w = ((1 << s)-1) * (y.bit_count() // l.bit_count())
                add(s-1, y, l, w)
                for p in hp(l):
                    add(s-1, y, p, w)
            assert sum(row.values()) == (1 << j)-1
            rows.extend([i]*len(row))
            cols.extend(row)
            weights.extend(row.values())
        levels[j-1] = list(ids)
        covers[j] = csr_matrix((np.array(weights, dtype=np.int64), (rows, cols)),
                               shape=(len(levels[j]), len(ids)))
    print((a,b), "ambient subspace orbit counts by rank:", list(map(len, levels)), flush=True)

    full, thin = [], []
    for u in range(1 << n):
        v, aa = u >> a, u & ((1 << a)-1)
        if not v:
            full.append(allcases)
            thin.append(0)
        else:
            full.append(sum(1 << i for i,c in enumerate(reps)
                            if c[v-1] == 4 or (c[v-1] == 3 and not aa)))
            thin.append(sum(1 << i for i,c in enumerate(reps)
                            if c[v-1] == 2 or (c[v-1] == 1 and not aa)))

    @lru_cache(None)
    def hits(m, isfull):
        cols = full if isfull else thin
        ans = 0
        for u in bits(m):
            ans |= cols[u]
        return ans

    @lru_cache(None)
    def valid(y, l):
        # The available projected points must escape every hyperplane of Y.
        ans = allcases
        for p in hp(y):
            ans &= hits(y ^ p, True) | hits(l & ~p, False)
            if not ans:
                break
        return ans.to_bytes((N+7)//8, "little")

    active = []
    for layer in levels:
        raw = b"".join(valid(y, l) for s,y,l in layer)
        active.append(np.unpackbits(np.frombuffer(raw, dtype=np.uint8).reshape(len(layer), -1),
                                    axis=1, bitorder="little")[:, :N])
    assert np.all(active[0]) and np.all(active[r])

    # F* = K^{-1}, K_j=(-1)^j(1+...+x^j); H*=F* T, T_j=(-x)^j.
    # At the top these combine to omit the last monomial of K_j.
    result = []
    for start in range(0, N, 32):
        stop = min(start+32, N)
        batch = stop-start
        accum = [np.zeros((len(layer), j+1 if j<r else r, batch), dtype=np.int64)
                 for j,layer in enumerate(levels)]
        accum[0].fill(1)
        for d in range(r):
            val = accum[d]
            val *= active[d][:,None,start:stop]
            for j in range(d+1, r+1):
                g = j-d
                val = (covers[j] @ val.reshape(len(levels[j-1]), -1)).reshape(
                    len(levels[j]), d+1, batch)
                if g > 1:
                    # An ambient d-space lies in 2^g-1 hyperplanes of a
                    # containing j-space. Do not mask intermediate spaces.
                    val //= (1 << g)-1
                for shift in range(g+1-int(j==r)):
                    dst = accum[j][:,shift:shift+d+1,:]
                    if g & 1:
                        dst += val
                    else:
                        dst -= val
        for col in accum[r][0].T:
            h = tuple(map(int, col))
            assert h == h[::-1]
            gam = []
            for k in range((r-1)//2+1):
                gam.append(h[k]-sum(gam[i]*comb(r-1-2*i,k-i) for i in range(k)))
            result.append(tuple(gam))
    triangle = (1,1,0,1,0,0,0)
    assert result[index[owner[triangle]]][0] == 2**comb(a+b,2)
    assert result[index[owner[(4,)*7]]][0] == 2**comb(r,2)
    return result

z = sp.Symbol("z")
@lru_cache(None)
def sturm(g):
    P = sp.Poly.from_list(g[::-1], z, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    def variations(vals):
        signs = [1 if v>0 else -1 for v in vals if v]
        return sum(i!=j for i,j in zip(signs,signs[1:]))
    vminus = variations([p.LC()*(-1)**p.degree() for p in chain])
    vzero = variations([p.eval(0) for p in chain])
    vplus = variations([p.LC() for p in chain])
    return int(P.degree()), int(Q.degree()), vminus, vzero, vplus, bool(P.eval(0)==0)

outputs = {}
for a,b in ((2,4),(3,3)):
    gs = compute(a,b)
    outputs[a,b] = gs
    hist = Counter(sturm(g) for g in gs)
    print((a,b), "distinct gamma:", len(set(gs)), "Sturm (deg,sqfdeg,V-,V0,V+,zero):", hist)
    for c in [(2,2,3,4,0,0,0), (2,2,4,3,0,0,0), (4,)*7]:
        print("control", (a,b), c, gs[index[owner[c]]])
    for c,g in zip(reps,gs):
        deg,sq,vn,v0,vp,zero = sturm(g)
        if not zero and vn-v0 < sq:
            H = sp.Poly(sum(t*z**i*(1+z)**(8-2*i) for i,t in enumerate(g)), z)
            print("DEFICIT", (a,b), c, g, H.all_coeffs(), H.sqf_part().degree(),
                  H.sqf_part().count_roots(-sp.oo,0), flush=True)
            break
    print(flush=True)

# Look for a common, directly checkable quartic sign certificate.
distinct = set(g for gs in outputs.values() for g in gs)
cuts = sorted({Fraction(i,2**j) for i in range(1,33) for j in range(9)}, reverse=True)
def scaled(g,t):
    n,d = -t.numerator,t.denominator
    return sum(c*n**i*d**(4-i) for i,c in enumerate(g))
signs = {}
for t in cuts:
    vals = [scaled(g,t) for g in distinct]
    signs[t] = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
triples = [(u,v,w) for u in cuts if signs[u]==-1 for v in cuts if v<u and signs[v]==1
           for w in cuts if w<v and signs[w]==-1]
if triples:
    best = min(triples,key=lambda t:sum(v.numerator+v.denominator for v in t))
    print("common interior cuts:", tuple(str(-v) for v in best),
          "minimum absolute denominator-cleared margins:",
          tuple(min(abs(scaled(g,v)) for g in distinct) for v in best))
print("distinct gamma across both:", len(distinct))
```
