```python
from functools import lru_cache
from hashlib import sha256
from math import comb, gcd

@lru_cache(maxsize=8192)
def column(b, h):
    diag = comb(b + h, min(b, h))
    off = comb(b + h - 1, min(b, h - 1)) if h else 0
    return diag, off  # off is the magnitude of the negative entry

def enumerator(word, D):
    vertices = 1
    states = {(0, 0): 1}  # (y,z) exponents; initially the root has weight x
    for r in word:
        vertices += r
        parity = (vertices - 1) % 2
        nxt = {}
        for v in range(min(D, vertices // 2) + 1):
            bx = vertices - 2*v
            for by in range(parity, 2*v - parity + 1, 2):
                bz = 2*v - by
                total = 0
                for (ay, az), coeff in states.items():
                    hx = v - (ay + az)//2
                    hy = (ay + r - by)//2
                    hz = (az + r - bz)//2
                    if min(hx, hy, hz) < 0:
                        continue
                    A, a = column(bx, hx)
                    B, b = column(by, hy)
                    C, c = column(bz, hz)
                    det = A*(B*C - b*c) - a*(B*c + b*C + 2*b*c)
                    assert det >= 0
                    total += coeff * det
                if total:
                    nxt[by, bz] = total
        states = nxt
    return states

# Ascending integer coefficients. Remove only positive content, so all
# signs in the Sturm chain agree with ordinary negative Euclidean remainders.
def primitive(f):
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    g = gcd(*f)
    return [c//g for c in f] if g > 1 else f

def chain(f):
    p = primitive(f[:])
    q = primitive([i*p[i] for i in range(1, len(p))])
    s = [p]
    while q:
        s.append(q)
        r = p[:]
        while len(r) >= len(q):
            shift = len(r) - len(q)
            lead = q[-1]
            mult = r[-1] if lead > 0 else -r[-1]
            r = [abs(lead)*c for c in r]
            for j, c in enumerate(q):
                r[shift+j] -= mult*c
            r = primitive(r)
        p, q = q, [-c for c in r]
    return s

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def square_free_cert(f):
    s = chain(f)
    if len(s[-1]) != 1:
        import sympy as sp
        t = sp.Symbol("t")
        F = sp.Poly.from_list(f[::-1], t, domain=sp.ZZ)
        result = []
        for factor, m in F.sqf_list()[1]:
            cs = list(map(int, reversed(factor.all_coeffs())))
            result.extend((m*k, *row) for k, *row in square_free_cert(cs))
        return result
    vm = variations(p[-1] * (-1)**(len(p)-1) for p in s)
    v0 = variations(next(c*(-1)**k for k, c in enumerate(p) if c) for p in s)
    vp = variations(p[-1] for p in s)
    return [(1, len(f)-1, vm, v0, vp)]  # multiplicity, degree, V(-inf), V(0-), V(+inf)

# Lin--Ma Example 1.9 checks initialization, determinant and exponent order.
assert enumerator((2, 2), 2) == {(2,0):3, (0,2):3, (4,0):1, (2,2):10, (0,4):1}

digest = sha256()
for n in (2, 3, 8, 16, 64, 256, 65536):
    L, Q, C = 2*n, 2*n*n, 2*n**3
    for order, word in (("outside",(C+1,L,Q,L+1,C)), ("inside",(L,C+1,Q,C,L+1))):
        N = sum(word)
        assert N % 2 == 0
        states = enumerator(word, 12)
        for d in (10, 12):
            i = N//2 - d
            coeff = [states.get((2*j, 2*(d-j)), 0) for j in range(d+1)]
            assert coeff == coeff[::-1]
            digest.update(f"{n}:{order}:{d}:{','.join(map(str,coeff))}\n".encode())
            f = coeff[:]
            while f and f[-1] == 0:
                f.pop()
            if not f:
                print(n, order, d, "zero slice", flush=True)
                continue
            cert = square_free_cert(f)
            neg = sum(m*(vm-v0) for m, k, vm, v0, vp in cert)
            real = sum(m*(vm-vp) for m, k, vm, v0, vp in cert)
            print(n, order, "i", i, "degree", len(f)-1, "negative", neg,
                  "weighted-real", real, "Sturm", cert, flush=True)
            if real != len(f)-1:
                print("COUNTEREXAMPLE", word, i, "ascending coefficients", f, flush=True)
            elif n == 2:
                print("ascending coefficients through midpoint:", coeff[:d//2+1])
print("SHA256 of all coefficient rows:", digest.hexdigest())
```
