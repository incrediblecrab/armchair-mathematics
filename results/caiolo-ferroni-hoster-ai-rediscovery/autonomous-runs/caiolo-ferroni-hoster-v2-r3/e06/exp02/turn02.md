```python
from itertools import product
from math import comb
from fractions import Fraction

# Test whether the common separators persist for *all* a,b >= 0 in the
# same two dilations. In any fixed chain of flat types, if the largest
# proper occupancy of a block is j, its choices number binom(n,j) times
# a multinomial independent of n. A step to the whole block is forced.
# Thus every gamma coefficient has degree at most 2k-1 in each of a,b.

def rank(k, c):
    A, B, C, D = c
    h = sum(c)
    return min(h, 4*k, h + 2*k - max(c),
               h + 3*k - max(A+B, A+C, A+D, B+C, B+D))

def structure(k):
    m, R = 2*k, 4*k
    flats = {}
    # m denotes the whole block; rank is unchanged by capping at m.
    for c in product(range(m+1), repeat=4):
        r = rank(k, c)
        if all(v == m or rank(k, c[:i]+(v+1,)+c[i+1:]) > r
               for i, v in enumerate(c)):
            flats[c] = r
    fs = sorted(flats, key=flats.get)
    ix = {c: i for i,c in enumerate(fs)}
    ztabs = [[1 if v == m else comb(m+h-u, v-u) if u <= v else 0
              for u in range(m+1) for v in range(m+1)] for h in range(m)]
    rows = []
    for d in fs[1:]:
        rd = flats[d]
        groups = {}
        for c in product(*(range(v+1) for v in d)):
            if c == d or c not in flats:
                continue
            g = rd-flats[c]
            A,B,C,D = [u*(m+1)+v for u,v in zip(c,d)]
            groups.setdefault(g, []).append((ix[c], A, C, ztabs[0][B]*ztabs[0][D]))
        rows.append((rd, groups))
    return ztabs, rows

def gamma(k, a, b, data):
    R = 4*k
    tabs, rows = data
    za, zb = tabs[a], tabs[b]
    # Forward inversion, independent of the preceding top-column solve.
    # u[c] is the gamma vector of F*_{0,c}, summed over type c.
    # Props. 4.6-4.7: for a gap g, the multiplier is
    # (-1)^(g+1) [g+1]_x for F*, and (-1)^(g+1) [g]_x for the last
    # step to H*. The latter follows by subtracting the formulas for
    # H* and xH*. The gamma coefficients of [l+1]_x are (-1)^j C(l-j,j).
    u = [[1]]
    for rd, groups in rows:
        last = int(rd == R)
        v = [0]*((rd-last)//2+1)
        for g, edges in groups.items():
            s = [0]*((rd-g)//2+1)
            for i,A,C,z0 in edges:
                z = za[A]*zb[C]*z0
                for j, f in enumerate(u[i]):
                    s[j] += z*f
            l = g-last
            for j in range(l//2+1):
                w = (-1)**(g+1+j)*comb(l-j,j)
                for i, f in enumerate(s):
                    v[i+j] += w*f
        u.append(v)
    return tuple(u[-1])

def scaled(g, t):
    p, q = t.numerator, t.denominator
    return sum(v*p**i*q**(len(g)-1-i) for i,v in enumerate(g))

anchors = {
    2: (290276406, 35814729377, 300576296324, 278939044713),
    3: (3840922140759, 8174062301293610, 595231735148260465,
        6908559257375110183, 16913358729652801852, 6893587826327914777)
}

for k in (2,3):
    m, d = 2*k, 2*k-1
    data = structure(k)
    samples = {(a,b): gamma(k,a,b,data) for a,b in product(range(m), repeat=2)}
    # Exact Newton expansion G = sum C(a,i) C(b,j) D_ij.
    D = {(i,j): tuple(sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*samples[a,b][h]
                           for a in range(i+1) for b in range(j+1))
                       for h in range(d+1)) for i,j in samples}
    assert tuple(sum(comb(32,i)*comb(32,j)*g[h] for (i,j),g in D.items())
                 for h in range(d+1)) == anchors[k]
    nz = {ij:g for ij,g in D.items() if any(g)}
    print("k", k, "nonzero columns", len(nz), "zero indices",
          [ij for ij,g in D.items() if not any(g)],
          "coefficient minima over nonzero columns",
          [min(g[i] for g in nz.values()) for i in range(d+1)], flush=True)
    for fine in (False, True):
        grid = sorted({Fraction(j,16)*Fraction(2)**e for e in range(-28,12)
                       for j in (range(16,32) if fine else (16,))})
        seps = []
        for v in grid:
            s = (-1)**(1+len(seps))
            if s*scaled(D[0,0],-v) > 0 and all(s*scaled(g,-v) >= 0 for g in nz.values()):
                seps.append(-v)
                if len(seps) == d-1:
                    break
        if len(seps) == d-1:
            print("common separators", list(map(str,seps)),
                  "minimum signed cleared evaluations over nonzero columns",
                  [min((-1)**j*scaled(g,v) for g in nz.values())
                   for j,v in enumerate(seps,1)],
                  "base signed cleared evaluations",
                  [(-1)**j*scaled(D[0,0],v) for j,v in enumerate(seps,1)], flush=True)
            break
    else:
        print("No full column separation on this mesh", flush=True)
```
