```python
from itertools import product, accumulate
from math import comb
import sympy as sp

t = sp.Symbol("t")
pairs = [(3, 3), (3, 4), (4, 4)]
B = [[comb(n, j) for j in range(n + 1)] for n in range(39)]
results = {}

def compute(shared):
    k = 1 if shared else 2
    p2 = 1 if shared else 2
    def rank(c, a, b, mask):
        marks = mask | (1 if a >= 2 else 0) | (p2 if b >= 2 else 0)
        return int(a > 0) + int(b > 0) + min(2, c + marks.bit_count())

    # Each entry is an upper interval [E\T,E], indexed by its cyclic complement T.
    states = {}
    for c, a, b, mask in product(range(31-k), range(5), range(5), range(1 << k)):
        s = (c, a, b, mask)
        r = rank(*s)
        if ((c and rank(c-1, a, b, mask) != r) or
            (a and rank(c, a-1, b, mask) != r) or
            (b and rank(c, a, b-1, mask) != r) or
            any(rank(c, a, b, mask ^ bit) != r
                for bit in (1, 2) if mask & bit)):
            continue
        d = c + a + b + mask.bit_count() - r
        if d == 0:
            assert s == (0, 0, 0, 0)
            states[s] = (0, [1])
            continue

        # (F*)^{-1} H* = (zeta^rev)^sgn, by Propositions 4.6-4.7.
        # Difference arrays multiply H(U) by 1+x+...+x^(d-e).
        diff = [0] * (d+2)
        for i, j, l in product(range(c+1), range(a+1), range(b+1)):
            w = B[c][i] * B[a][j] * B[b][l]
            sub = mask
            while True:
                val = states.get((i, j, l, sub))
                if val is not None:
                    e, h = val
                    delta = d-e
                    assert delta > 0
                    weight = w if delta % 2 else -w
                    for z, coeff in enumerate(h):
                        term = weight * coeff
                        diff[z] += term
                        diff[z+delta+1] -= term
                if sub == 0:
                    break
                sub = (sub-1) & mask
        h = list(accumulate(diff))[:d+1]
        h[d] += (-1)**d
        assert h.pop() == 0 and h == h[::-1] and min(h) > 0
        states[s] = (d, h)

    for m, (u, v) in product(range(6, 31), pairs):
        mask = (1 << k)-1
        d, h = states[m-k, u, v, mask]
        assert d == m+u+v-4
        # Independently check the constant term as T_primal(0,1).
        mu = 0
        for c, a, b, sub in product(range(min(m-k,4)+1), range(u+1),
                                     range(v+1), range(1 << k)):
            n = c+a+b+sub.bit_count()
            if n == rank(c,a,b,sub):
                mu += (-1)**n * B[m-k][c] * B[u][a] * B[v][b]
        assert h[0] == mu
        D = d-1
        rem = h.copy()
        gamma = []
        for j in range(D//2+1):
            g = rem[j]
            gamma.append(g)
            for i, coeff in enumerate(B[D-2*j]):
                rem[i+j] -= g*coeff
        assert not any(rem) and min(gamma) >= 0
        results[m,u,v,shared] = (h, gamma)

def variations(signs):
    signs = [z > 0 for z in signs if z != 0]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(p):
    seq = [p.primitive()[1], p.diff().primitive()[1]]
    while True:
        a, b = seq[-2:]
        # Positive leading coefficient makes prem a positive multiple of rem.
        c = -a.prem(b if b.LC() > 0 else -b)
        if c.is_zero:
            break
        seq.append(c.primitive()[1])
    return (p.degree()-seq[-1].degree(),
            variations([(-1)**q.degree()*q.LC() for q in seq]),
            variations([q.TC() for q in seq]),
            variations([q.LC() for q in seq]))

compute(True)
compute(False)
print("computed", len(results), "exact H* and Gamma polynomials", flush=True)

eps = sp.Rational(1, 10**26)
scale = 10**9
def enclosure(lo, hi):
    return int(sp.floor(scale*lo)), int(sp.ceiling(scale*hi))

gaps, variations_seen, bad = {}, set(), []
for key, (h, gamma) in results.items():
    p = sp.Poly.from_list(gamma[::-1], gens=t, domain=sp.ZZ)
    sf, vm, vz, vp = sturm(p)
    variations_seen.add((p.degree(), sf, vm, vz, vp))
    if vm-vz != sf:
        print("FAIL", key, "H* ascending", h, "Gamma ascending", gamma,
              "sqfree degree and variations", (sf,vm,vz,vp), flush=True)
        bad.append(key)
        continue
    intervals = p.intervals(eps=eps)
    roots = [(-hi, -lo) for (lo,hi), mult in reversed(intervals)]
    assert len(roots) == sf and all(0 < lo <= hi for lo,hi in roots)
    bounds = [(b[0]/a[1], b[1]/a[0]) for a,b in zip(roots, roots[1:])]
    lo = min(z[0] for z in bounds)
    hi = min(z[1] for z in bounds)
    closest = [i+1 for i,(l,r) in enumerate(bounds) if l <= hi]
    gaps[key] = (lo, hi, closest)

print("Sturm tuples (degree, sqfree degree, V(-inf), V(0), V(+inf)):",
      sorted(variations_seen))
for shared in (True, False):
    key = (6,3,3,shared)
    print("sample", key, "H*, Gamma ascending:", *results[key])

if not bad:
    print("Gap bounds below are integer enclosures in units of 10^-9; indices start at smallest magnitude.")
    print("Total distinct negative Gamma roots:", sum(len(g)-1 for h,g in results.values())
          if all(d == s for d,s,_,_,_ in variations_seen) else "multiplicities present")
    for u,v in pairs:
        for shared in (True,False):
            row = [gaps[m,u,v,shared] for m in range(6,31)]
            best = min(range(25), key=lambda i: row[i][1])
            print((u,v,"shared" if shared else "distinct"),
                  "selected (m,gap enclosure,lower root index):",
                  [(m,enclosure(*row[m-6][:2]),row[m-6][2]) for m in (6,12,18,24,30)],
                  "min m",best+6, "certified decreases",
                  sum(row[i+1][1] < row[i][0] for i in range(24)))
        same = [gaps[m,u,v,True] for m in range(6,31)]
        skew = [gaps[m,u,v,False] for m in range(6,31)]
        print((u,v), "shared gap smaller / larger / unresolved:",
              sum(a[1] < b[0] for a,b in zip(same,skew)),
              sum(b[1] < a[0] for a,b in zip(same,skew)),
              sum(not (a[1] < b[0] or b[1] < a[0]) for a,b in zip(same,skew)))
    win = min(gaps, key=lambda key: gaps[key][1])
    competitors = [key for key in gaps if gaps[key][0] <= gaps[win][1]]
    print("global min", win, enclosure(*gaps[win][:2]), "possible minimizers", competitors)
    print("polynomial pairs changed by moving attachment:",
          sum(results[m,u,v,True] != results[m,u,v,False] for m,(u,v) in product(range(6,31),pairs)))
```
