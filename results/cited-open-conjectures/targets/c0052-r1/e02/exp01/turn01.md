```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

R = (10, 16, 22)
H = max(R) + 1
# Each u-layer is homogeneous, so z's exponent is implicit. Encode x^a y^b
# by 64*a+b; no product below has total degree greater than 47.
K = 64
one = {0: 1}

def add_product(out, left, right):
    get = out.get
    for p, v in left.items():
        for q, w in right.items():
            k = p + q
            out[k] = get(k, 0) + v*w

def layer(A, B, h):
    out = {}
    for j in range(h + 1):
        add_product(out, A[j], B[h-j])
    return out

# X=x+uYZ, Y=y+uXZ, Z=z+uXY, specialized at z=1.
X, Y, Z = [{K: 1}], [{1: 1}], [one]
for h in range(1, H+1):
    X.append(layer(Y, Z, h-1))
    Y.append(layer(X, Z, h-1))
    Z.append(layer(X, Y, h-1))

@cache
def power(axis, e):
    if e == 0:
        return [one] + [{} for _ in range(H)]
    base = (X, Y, Z)[axis]
    if e == 1:
        return base
    prev = power(axis, e-1)
    return [layer(prev, base, h) for h in range(H+1)]

# Independent first-block check: [v^h] ((w+zv)/(1-v^2))^m.
def phi_terms(m, h):
    for j in range(h % 2, min(m, h)+1, 2):
        k = (h-j)//2
        yield m-j, comb(m, j)*comb(m+k-1, k)

def first_block(r):
    ans = defaultdict(Fraction)
    for e in range(1, r+1):
        o = r+1-e
        for a, v in phi_terms(e, o):
            for b, w in phi_terms(o, e-1):
                ans[K*a+b] += Fraction(v*w, e)
    assert dict(ans) == X[r]
    return X[r]

def singleton(F, degree):
    out = defaultdict(int)
    for key, v in F.items():
        a, b = divmod(key, K)
        c = degree-a-b
        if a:
            out[key-K+1] += a*v
        if b:
            out[key+K-1] += b*v
        if c:
            out[key+K+1] += c*v
    return out

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(P):
    S = P.exquo(P.gcd(P.diff())).primitive()[1]
    chain = [S, S.diff().primitive()[1]] if S.degree() else [S]
    while chain[-1].degree() > 0:
        rem = -chain[-2].to_field().rem(chain[-1].to_field())
        assert not rem.is_zero
        # Both normalizations divide by positive constants only.
        chain.append(rem.clear_denoms(convert=True)[1].primitive()[1])
    pos = [int(sp.sign(f.LC())) for f in chain]
    neg = [s*(-1)**f.degree() for f, s in zip(chain, pos)]
    return S.degree(), variations(neg), variations(pos)

t = sp.Symbol("t")
nrows = nbad = total_degree = total_real = 0
for r in R:
    prefix = singleton(first_block(r), r+1)
    k = r+2
    assert sum(prefix.values()) == comb(2*r, r)
    sizes = (r-1, r, r+1)
    full = {s: defaultdict(int) for s in sizes}
    for key, coeff in prefix.items():
        a, b = divmod(key, K)
        c = k-a-b
        A, B, C = power(0, a), power(1, b), power(2, c)
        AB = [layer(A, B, h) for h in range(max(sizes)+1)]
        for s in sizes:
            for mon, v in layer(AB, C, s).items():
                full[s][mon] += coeff*v

    for s in sizes:
        N = r+1+s
        n = N//2
        assert sum(full[s].values()) == sum(prefix.values()) * (
            k*comb(2*s+k, s)//(2*s+k))
        rows = defaultdict(lambda: defaultdict(int))
        for key, v in full[s].items():
            a, b = divmod(key, K)
            c = N+1-a-b
            assert c >= 0 and a%2 == (N+1)%2 and b%2 == c%2 == N%2
            rows[a//2][b//2] += v
        results = []
        for i in range(n//2-2, n//2+3):
            coeffs = [rows[i][j] for j in range(n-i+1)]
            assert coeffs == coeffs[::-1] and coeffs[0] > 0
            P = sp.Poly.from_list(coeffs[::-1], t, domain=sp.ZZ)
            d = P.degree()
            ds, vm, vp = sturm(P)
            results.append((i, d, ds, vm, vp))
            nrows += 1
            total_degree += d
            total_real += vm-vp
            if vm-vp < ds:
                nbad += 1
                print("COUNTEREXAMPLE", (r, 1, s), i, "coefficients ascending",
                      coeffs, "squarefree degree and variations", (ds, vm, vp), flush=True)
            elif (r, s, i) == (10, 11, 7):
                print("Checkpoint", (r, 1, s), i, coeffs, (ds, vm, vp))
        print((r, 1, s), "(i, degree, squarefree degree, V-, V+):", results, flush=True)

print("Rows, deficits, sum of degrees, sum of distinct real-root counts:",
      nrows, nbad, total_degree, total_real)
```
