```python
from itertools import product
from functools import cache
from fractions import Fraction
from math import comb, prod
from collections import Counter
import sympy as sp

zero = (0, 0, 0, 0)
grid = (1, 2, 4, 16, 64, 256)
t = sp.Symbol("t")

def expand(g, d):
    return tuple(sum(a * comb(d-2*j, i-j) for j, a in enumerate(g)
                     if j <= i <= d-j) for i in range(d+1))

def make_family(c):
    k = tuple(c[i] + c[(i+1) % 4] for i in range(4))
    r = sum(c)
    hall = []
    for S in range(16):
        N = S | ((S << 1) & 15) | (S >> 3)
        cap = sum(c[i] for i in range(4) if N >> i & 1)
        hall.append((cap, tuple(i for i in range(4) if not (S >> i & 1))))

    @cache
    def rank(y):
        return min(cap + sum(y[i] for i in outside) for cap, outside in hall)

    # k_i encodes a full class: no matching ever uses more than k_i of its elements.
    flats = sorted((rank(y), y) for y in product(*(range(ki+1) for ki in k))
                   if all(y[i] == k[i] or rank(y[:i]+(y[i]+1,)+y[i+1:]) > rank(y)
                          for i in range(4)))
    assert flats[0] == (0, zero) and flats[-1] == (r, k)
    print("slots", c, "flat profile counts by rank", sorted(Counter(a for a, _ in flats).items()))

    # Each entry is a polynomial in x keyed by the exponents e in prod_i C(n_i,e_i).
    # F_z depends on n_i only for classes full in z. Thus a newly full class
    # supplies a fresh binomial factor, never a product in the same variable.
    polys, flags = [], []
    for idx, (ry, y) in enumerate(flats):
        if idx == 0:
            polys.append({zero: [1]})
            flags.append({0: 1})
            continue
        top = y == k
        out, chains = {}, {0: 1}
        for j, (rz, z) in enumerate(flats[:idx]):
            if rz >= ry or any(a > b for a,b in zip(z,y)):
                continue
            d = ry-rz
            scalar = prod(comb(y[i], z[i]) for i in range(4) if y[i] < k[i])
            fresh = tuple(z[i] if z[i] < k[i] == y[i] else 0 for i in range(4))
            if rz:
                # Independent flag-h computation at n=k+1, counting the last proper flat.
                mult = scalar * prod(comb(k[i]+1, fresh[i]) for i in range(4))
                bit = 1 << (rz-1)
                for mask, a in flags[j].items():
                    chains[mask | bit] = chains.get(mask | bit, 0) + mult*a
            signed = scalar if d % 2 else -scalar
            for key, p in polys[j].items():
                assert not any(a*b for a,b in zip(key, fresh))
                e = tuple(a+b for a,b in zip(key, fresh))
                q = out.setdefault(e, [0]*(ry+1-int(top)))
                # Prop. 4.6: [1+...+x^d]. At the top Prop. 4.7 cancels x^d.
                for h, a in enumerate(p):
                    v = signed*a
                    for shift in range(d+1-int(top)):
                        q[h+shift] += v
        polys.append(out)
        flags.append(chains)

    U = {}
    m = (r-1)//2
    for e, h in polys[-1].items():
        g = []
        for j in range(m+1):
            g.append(h[j] - sum(a*comb(r-1-2*i,j-i) for i,a in enumerate(g)))
        assert expand(g, r-1) == tuple(h)
        if any(g):
            U[e] = tuple(g)

    beta = [flags[-1].get(mask, 0) for mask in range(1 << (r-1))]
    for b in range(r-1):
        for mask in range(len(beta)):
            if mask & (1 << b):
                beta[mask] -= beta[mask ^ (1 << b)]
    gf = [0]*(m+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            gf[S.bit_count()] += beta[(len(beta)-1) ^ S]
    base = tuple(x+1 for x in k)
    assert evaluate(U, base) == tuple(gf)
    print("base n", base, "G", tuple(gf), "H*", expand(gf, r-1))

    # Vandermonde in four separate variables h_i=n_i-k_i-1.
    B = {}
    for e, g in U.items():
        for p in product(*(range(a+1) for a in e)):
            w = prod(comb(base[i], e[i]-p[i]) for i in range(4))
            acc = B.setdefault(p, [0]*(m+1))
            for j,a in enumerate(g):
                acc[j] += w*a
    return k, U, {p:g for p,g in B.items() if any(g)}

def evaluate(table, args):
    ans = [0]*len(next(iter(table.values())))
    for e,g in table.items():
        w = prod(comb(n,j) for n,j in zip(args,e))
        for j,a in enumerate(g):
            ans[j] += w*a
    return tuple(ans)

@cache
def merge(a,b):
    # C(h,a)C(h,b), grouped by union cardinality.
    return tuple((l, comb(l,a)*comb(a,a+b-l)) for l in range(max(a,b),a+b+1))

def specialize(B, order):
    out = {}
    for p,g in B.items():
        a,b,c,d = (p[i] for i in order)
        for i,v in merge(a,b):
            for j,w in merge(c,d):
                q = out.setdefault((i,j), [0]*len(g))
                for h,x in enumerate(g):
                    q[h] += v*w*x
    return {p:g for p,g in out.items() if any(g)}

def cut_certificate(B):
    base = (0,)*len(next(iter(B)))
    m = len(B[base])-1
    cuts = sorted({Fraction(a,b) for a in range(1,21) for b in range(1,97)})
    def signed_values(cut, sign):
        if cut == "inf":
            return [g[m] for g in B.values()], B[base][m]
        a,b = cut.numerator, cut.denominator
        weights = [sign*(-a)**i*b**(m-i) for i in range(m+1)]
        def v(g):
            return sum(x*y for x,y in zip(g,weights))
        return [v(g) for g in B.values()], v(B[base])
    def good(cut, sign):
        v,b = signed_values(cut, sign)
        return b > 0 and min(v) >= 0
    if not good(Fraction(0),1) or not good("inf",1):
        return print("no endpoint certificate")
    # Prefer simple fractions, subject to all cuts being in the correct order.
    costs = {Fraction(0): (0, ())}
    for i in range(1,m):
        nxt = {}
        for q in cuts:
            prev = [v for cut,v in costs.items() if cut < q]
            if prev and good(q,(-1)**i):
                score, seq = min(prev)
                nxt[q] = (score + q.numerator + q.denominator, seq + (q,))
        costs = nxt
        if not costs:
            return print("no common coefficient cut through index", i)
    seq = min(costs.values())[1]
    stats = []
    for i,q in enumerate((Fraction(0),)+seq+("inf",)):
        v,b = signed_values(q,(-1)**i)
        stats.append((str(q), b, min(x for x in v if x>0), v.count(0)))
    print("nonzero Newton rows", len(B), "certificate (magnitude, signed scaled base,"
          " least positive coefficient, zero coefficients)", stats)

for c in ((1,2,1,3), (1,2,2,4)):
    k,U,B = make_family(c)
    r = sum(c)
    print("independent excesses", flush=True)
    cut_certificate(B)
    for name,order in (("adjacent",(0,1,2,3)), ("opposite",(0,2,1,3))):
        V = specialize(B, order)
        print(name, "shifted bidegrees", tuple(max(p[i] for p in V) for i in range(2)))
        cut_certificate(V)
        results = Counter()
        weakest = None
        for u,v in product(grid, repeat=2):
            s = (u,u,v,v) if name=="adjacent" else (u,v,u,v)
            n = tuple(a+b for a,b in zip(k,s))
            g = evaluate(U,n)
            assert evaluate(V,(u-1,v-1)) == g
            P = sp.Poly.from_list(list(reversed(g)), gens=t)
            distinct = P.sqf_part()
            neg = int(distinct.count_roots(-sp.oo,0))
            results[(distinct.degree(),neg)] += 1
            if neg != distinct.degree() or P.eval(0)==0:
                print("VERIFY CANDIDATE", c,n,g,expand(g,r-1),distinct,neg, flush=True)
            for i in range(1,len(g)-1):
                ratio = Fraction(g[i]**2,g[i-1]*g[i+1])
                entry = (ratio,u,v,i)
                if weakest is None or entry < weakest:
                    weakest = entry
        print("grid counts (square-free degree, negative roots)", dict(results),
              "min gamma_j^2/(gamma_{j-1}gamma_{j+1}), u,v,j", weakest, flush=True)
```
