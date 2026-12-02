```python
from math import comb, gcd, lcm, factorial
from itertools import accumulate
import sympy as sp

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    # Positive rescaling preserves the signs in a Sturm sequence.
    def primitive(p):
        c = gcd(*p)
        return [v // c for v in p] if c else []
    a = primitive(g)
    seq = [a]
    b = primitive([i * a[i] for i in range(1, len(a))])
    while b:
        seq.append(b)
        if len(b) == 1:
            break
        r = a[:]
        while len(r) >= len(b):
            shift = len(r) - len(b)
            m = abs(b[-1])
            n = r[-1] * (1 if b[-1] > 0 else -1)
            r = [m * v for v in r]
            for i, v in enumerate(b):
                r[i + shift] -= n * v
            while r and not r[-1]:
                r.pop()
        a, b = b, primitive([-v for v in r])
    assert len(seq[-1]) == 1  # input must be square-free
    return (variations([(-1)**(len(p)-1) * p[-1] for p in seq]),
            variations([p[0] for p in seq]))

def squarefree_counts(g):
    t = sp.Symbol("t")
    p = sp.Poly.from_list(g[::-1], gens=t, domain=sp.ZZ)
    result = []
    for f, mult in p.sqf_list()[1]:
        a, b = sturm([int(c) for c in f.all_coeffs()[::-1]])
        result.append((mult, f.degree(), a, b, a-b))
    return result

def negative_count(g):
    # On 0<s<1, (1-s)^d Gamma(-s/(1-s)) has Bernstein controls
    # (-1)^i gamma_i / binom(d,i). Descartes with 0 or 1 variation
    # gives an exact open-interval root count. Split at dyadic midpoints.
    d = len(g)-1
    bins = [comb(d,i) for i in range(d+1)]
    scale = lcm(*bins)
    controls = [(-1)**i * c * (scale//bins[i]) for i,c in enumerate(g)]
    stack = [(controls, 0)]
    roots = depth = 0
    while stack:
        row, level = stack.pop()
        depth = max(depth, level)
        v = variations(row)
        if v <= 1:
            roots += v
            continue
        if level == 160:
            return None, depth
        left, right = [], []
        for j in range(d, -1, -1):
            left.append(row[0] << j)
            right.append(row[-1] << j)
            if j:
                row = [a+b for a,b in zip(row, row[1:])]
        roots += (row[0] == 0)
        stack.extend(((left, level+1), (right[::-1], level+1)))
    return roots, depth

def sweep(q, B):
    # w(b,k) = [z^k] product_i(z+a_i), for a_i=i or q^(i-1).
    w, T = [1], [[1]]
    family = "K" if q is None else f"PG(q={q})"
    tested = maxdepth = 0
    for b in range(1, B+1):
        a = b if q is None else q**(b-1)
        w = [a*u+v for u,v in zip(w+[0], [0]+w)]
        h, diff = [0]*b, [0]*(b+1)
        for k, p in enumerate(T):
            gap = b-k
            for i, c in enumerate(p):
                v = w[k]*c
                h[i] += v
                if gap >= 2:
                    diff[i+1] += v
                    diff[i+gap] -= v
        tb = list(accumulate(diff))[:b]
        T.append(tb)
        h = [u+v for u,v in zip(h,tb)]
        assert h == h[::-1]
        assert h[0] == (factorial(b) if q is None else q**comb(b,2))
        residual, g = h[:], []
        for i in range((b-1)//2+1):
            c = residual[i]
            g.append(c)
            for j in range(b-2*i):
                residual[i+j] -= c * comb(b-1-2*i,j)
        assert not any(residual) and min(g) > 0
        if q is None and b == 7:
            assert g == [5040,147518,416724,85680]
        if b < (8 if q is None else 3):
            continue
        count, depth = negative_count(g)
        tested += 1
        maxdepth = max(maxdepth, depth)
        if count != len(g)-1 or b <= 10:
            cert = squarefree_counts(g)
            total = sum(mult*nr for mult,deg,vm,v0,nr in cert)
            if total != len(g)-1:
                print("COUNTEREXAMPLE", family, "rank", b,
                      "Gamma ascending", g, "square-free Sturm",
                      "(multiplicity,degree,V(-inf),V(0),negative roots)", cert,
                      flush=True)
                return False
            if count != len(g)-1:
                print("Sturm resolved subdivision", family, b, cert, flush=True)
            if b == 8 and q in (None, 2):
                print("EXAMPLE", family, "rank", b, "Gamma ascending", g,
                      "square-free Sturm", cert, flush=True)
    print("PASS", family, "ranks", (8 if q is None else 3), "through", B,
          "cases", tested, "largest gamma degree", (B-1)//2,
          "max dyadic subdivision depth", maxdepth, flush=True)
    return True

for q, B in [(None,100), (2,64), (3,64), (4,64), (5,64), (7,64)]:
    if not sweep(q,B):
        break
```
