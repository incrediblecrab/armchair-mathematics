```python
from collections import Counter
from functools import cache
from math import comb, gcd

@cache
def expand(p, q, h, k):
    """[u^k] A^p B^q C^h, keyed by (x exponent, y exponent); homogeneous."""
    if k == 0:
        return {(p, q): 1}
    if p:
        rest, split, shift = (p-1, q, h), (p-1, q+1, h+1), (1, 0)
    elif q:
        rest, split, shift = (p, q-1, h), (p+1, q-1, h+1), (0, 1)
    elif h:
        rest, split, shift = (p, q, h-1), (p+1, q+1, h-1), (0, 0)
    else:
        return {}
    # Expand one factor by A=x+uBC, B=y+uAC, or C=z+uAB.
    out = {(x+shift[0], y+shift[1]): v
           for (x, y), v in expand(*rest, k).items()}
    for key, v in expand(*split, k-1).items():
        out[key] = out.get(key, 0) + v
    return out

def grow(F, N, k):
    out = Counter()
    for (p, q), c in F.items():
        for key, v in expand(p, q, N+1-p-q, k).items():
            out[key] += c*v
    sites = N+1
    assert sum(out.values()) * (sites+2*k) == (
        sum(F.values()) * sites * comb(sites+2*k, k))
    return out

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [c//g for c in p] if g != 1 else p

def chain(p):
    a = primitive(p[:])
    b = primitive([j*a[j] for j in range(1, len(a))])
    seq = [a]
    while b:
        seq.append(b)
        r = a
        while len(r) >= len(b):
            shift = len(r)-len(b)
            scale = abs(b[-1])
            m = r[-1] if b[-1] > 0 else -r[-1]
            r = [x*scale for x in r]
            for j, x in enumerate(b):
                r[shift+j] -= m*x
            r = primitive(r)
        a, b = b, [-x for x in r]
    return seq

def certificate(p):
    seq = chain(p)
    degree = len(seq[0])-1
    g = seq[-1]
    if len(g) > 1:
        r = seq[0][:]
        quotient = [0]*(len(r)-len(g)+1)
        for k in reversed(range(len(quotient))):
            quotient[k], rem = divmod(r[k+len(g)-1], g[-1])
            assert rem == 0
            for j, x in enumerate(g):
                r[k+j] -= quotient[k]*x
        assert not any(r)
        seq = chain(quotient)
        assert len(seq[-1]) == 1
    def variations(minus):
        signs = [(s[-1] < 0) ^ (minus and len(s)%2 == 0) for s in seq]
        return sum(x != y for x, y in zip(signs, signs[1:]))
    return degree, len(seq[0])-1, variations(True), variations(False)

def run():
    fours = {(1, 0): 1}
    hist = Counter()
    total_roots = repeated = families = 0
    for a in range(1, 9):
        fours = grow(fours, 4*(a-1), 4)
        if a < 2:
            continue
        F = fours
        for b in range(1, 9):
            n = 2*a+b
            F = grow(F, 2*n-2, 2)
            if b < 2:
                continue
            families += 1
            child = grow(F, 2*n, 1)
            for i in range(1, n-3):
                d = n-i
                R = [F.get((2*i+1, 2*j), 0) for j in range(d+1)]
                prev = [F.get((2*i-1, 2*j), 0) for j in range(d+2)]
                A = [(2*i+1)*c for c in R]
                B = [2*((d+1-j)*prev[j] + (j+1)*prev[j+1])
                     for j in range(d+1)]
                S = [x+y for x, y in zip(A, B)]
                assert S == [child.get((2*i, 2*j+1), 0) for j in range(d+1)]
                assert S == S[::-1] and S[0] > 0
                deg, sf, vm, vp = cert = certificate(S)
                if (a, b, i) == (2, 2, 2):
                    print("Example (a,b,i); coefficients ascending; "
                          "(degree,squarefree degree,V(-inf),V(+inf)):",
                          (a,b,i), S, cert, flush=True)
                if vm-vp < sf:
                    print("HIT", (a,b,i), "S", S, cert)
                    print("First summand", A, certificate(A))
                    print("Polar summand", B, certificate(B))
                    return
                assert vm-vp == sf
                hist[deg] += 1
                repeated += (sf != deg)
                total_roots += vm-vp
    print("Families:", families, "rows:", sum(hist.values()),
          "sum of distinct real-root counts:", total_roots,
          "rows with a repeated root:", repeated)
    print("Passing rows by degree:", sorted(hist.items()))

run()
```
