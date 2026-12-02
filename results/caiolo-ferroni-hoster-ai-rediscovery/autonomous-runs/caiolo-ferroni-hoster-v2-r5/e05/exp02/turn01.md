```python
from itertools import product
from math import comb, prod
from sympy import Poly, ZZ, symbols

x = symbols("x")
C = [[comb(i, j) for j in range(i + 1)] for i in range(25)]
Avals, Bvals = (2, 4, 8, 16, 24), (2, 4)

def compute(third):
    points = [1, 2, third] + [i for i in range(1, 8) if i not in (1, 2, third)]
    ranks = []
    for mask in range(128):
        span = {0}
        for j, p in enumerate(points):
            if mask >> j & 1:
                span |= {z ^ p for z in span}
        ranks.append(len(span).bit_length() - 1)

    # H[u] is the dual Chow polynomial on [E\u, E], with ascending coefficients.
    # B H = Z, where B=(F*)^{-1} from Prop. 4.6 and Z_st=(-x)^rho_st
    # from Prop. 4.7. For nonempty u of nullity r, the empty-complement
    # term combined with Z gives (-1)^(r+1) (1+x+...+x^(r-1)).
    H = {}
    out = {}
    for u in product(*(range(m + 1) for m in (24, 4, 2, 1, 1, 1, 1))):
        mask = sum(1 << j for j, h in enumerate(u) if h)
        if not mask or any(h == 1 and ranks[mask ^ (1 << j)] < ranks[mask]
                           for j, h in enumerate(u)):
            continue
        r = sum(u) - ranks[mask]
        byrank = [[0] * k for k in range(r)]
        for w in product(*(range(h + 1) for h in u)):
            hw = H.get(w)
            if hw is None:
                continue
            k = len(hw)
            assert k < r
            mult = prod(C[p][q] for p, q in zip(u, w))
            row = byrank[k]
            for i, c in enumerate(hw):
                row[i] += mult * c

        h = [(-1)**(r + 1)] * r
        for k in range(1, r):
            d = r - k
            sign = (-1)**(d + 1)
            # Multiply by 1+x+...+x^d using a sliding sum.
            row, acc = byrank[k], 0
            for i in range(r):
                if i < k:
                    acc += row[i]
                if i >= d + 1:
                    acc -= row[i - d - 1]
                h[i] += sign * acc
        assert h == h[::-1] and min(h) > 0
        H[u] = h
        if u[0] in Avals and u[1] in Bvals and u[2:] == (2, 1, 1, 1, 1):
            out[u[:2]] = h
    assert len(out) == 10
    return out

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(h):
    p = Poly.from_list(h[::-1], x, domain=ZZ)
    q = p.sqf_part()
    chain = [q, q.diff()]
    while chain[-1].degree() > 0:
        f, g = chain[-2:]
        # Positive leading coefficient makes pseudo-division a positive
        # rescaling of the ordinary remainder, preserving the Sturm signs.
        gpos = g if g.LC() > 0 else -g
        rem = -f.prem(gpos)
        assert not rem.is_zero
        chain.append(rem.primitive()[1])
    left = variations([(-1)**s.degree() * s.LC() for s in chain])
    right = variations([s.eval(0) for s in chain])
    assert q.eval(0) != 0
    return (p.degree(), q.degree(), left, right, left - right)

def gamma(h):
    d = len(h) - 1
    g = []
    for j in range(d // 2 + 1):
        g.append(h[j] - sum(c * comb(d - 2*i, j - i) for i, c in enumerate(g)))
    return g

line, basis = compute(3), compute(4)
print("a b placement : degree sqf_degree V(-inf) V(0) distinct_negative")
for key in product(Avals, Bvals):
    for name, results in (("line", line), ("basis", basis)):
        h = results[key]
        cert = sturm(h)
        print(*key, name, ":", *cert, flush=True)
        if key == (2, 2) or cert[-1] != cert[1]:
            print("  H* ascending:", h)
            print("  gamma ascending:", gamma(h))
    dif = [v-u for u, v in zip(gamma(line[key]), gamma(basis[key]))]
    print("  basis-minus-line gamma: constant", dif[0], "coefficient signs",
          "".join("+" if v > 0 else "-" if v < 0 else "0" for v in dif))
```
