```python
from collections import Counter
from functools import cache
from itertools import product, permutations, accumulate
from math import comb, factorial
import sympy as sp

mu = (6, 4, 3, 1)
targets = [(4, 3, 3, 2, 2), (4, 4, 2, 2, 2)]
K, L, Q = 25, 700, 1 << 64
mask = Q**L - 1
# By (2.5) and the five-variable alternant, |b_ij| <= 5! * 10^14.
assert factorial(5) * 10**14 < Q // 2

def factor(z, e, inverse=False):
    # Evaluate 1-q^e or its inverse at q=Q modulo Q^700.
    assert e > 0
    if not inverse:
        return (z - (z << (64*e))) & mask
    while e < L:
        z = (z + (z << (64*e))) & mask
        e *= 2
    return z

@cache
def hooks(s, i, col):
    arm = s[i] - col
    leg = sum(row >= col for row in s[i+1:])
    return arm + K*(leg+1), arm+1 + K*leg

@cache
def strips(s, size):
    out = []
    for raw in product(*(range(lo, hi+1) for lo, hi in zip(s[1:]+(0,), s))):
        if sum(s) - sum(raw) != size:
            continue
        v = tuple(a for a in raw if a)
        # Macdonald branching psi_{s/v}: b_v/b_s in gained rows,
        # excluding gained columns, where b=(1-q^a t^(l+1))/(1-q^(a+1)t^l).
        ex = Counter()
        for i, row in enumerate(v):
            if row == s[i]:
                continue
            for col in range(1, row+1):
                cv, dv = hooks(v, i, col)
                cs, ds = hooks(s, i, col)
                if cv//K != cs//K:  # arms < K, so the column gained a cell
                    continue
                ex[cv] += 1
                ex[ds] += 1
                ex[dv] -= 1
                ex[cs] -= 1
        out.append((v, tuple((e,h) for e,h in ex.items() if h)))
    return out

@cache
def monomial(s, w):
    if not w:
        return int(not s)
    if len(s) > len(w) or any(sum(w[:h]) > sum(s[:h]) for h in range(1,len(w)+1)):
        return 0
    ans = 0
    for v, ex in strips(s, w[0]):
        z = monomial(v, w[1:])
        if z:
            for e,h in ex:
                for _ in range(abs(h)):
                    z = factor(z, e, h < 0)
            ans += z
    return ans & mask

def numerator(lam):
    # [x^(lambda+delta)] Delta(x) P_mu(x) in five variables.
    z = 0
    for p in permutations(range(5)):
        w = [lam[i] + p[i] - i for i in range(5)]
        if min(w) < 0:
            continue
        sign = (-1)**sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))
        z += sign * monomial(mu, tuple(sorted(filter(None,w), reverse=True)))
    z &= mask
    for i, row in enumerate(mu):
        for col in range(1,row+1):
            z = factor(z, hooks(mu,i,col)[0])
    B = {}
    for h in range(L):
        b = ((z + Q//2) % Q) - Q//2
        if b:
            B[h%25, h//25] = b
        z = (z-b)//Q
    return B

def expansion(B,k):
    v = [0]*(27*k+25)
    for (i,j), b in B.items():
        v[i+k*j] += b
    for _ in range(14):
        v = list(accumulate(v))
    D = 27*k+10
    assert v[:D+1] == v[D::-1] and not any(v[D+1:])
    return v

def at(v,d):
    return v[d] if 0 <= d < len(v) else 0

# Convert 14 consecutive integer evaluations at k=49,...,62 to the
# ascending power coefficients of 13! times the polynomial at k=49+x.
def shifted(values):
    out = [0]*14
    fall = [1]
    for s in range(14):
        a = values[0]*(factorial(13)//factorial(s))
        for h,c in enumerate(fall):
            out[h] += a*c
        fall = [b-s*c for b,c in zip([0]+fall,fall+[0])]
        values = [b-a for a,b in zip(values,values[1:])]
    while out and out[-1] == 0:
        out.pop()
    return out

X = sp.Symbol('x')
for lam, expected_degree in zip(targets, (10,9)):
    B = numerator(lam)
    layer0 = {i:b for (i,j),b in B.items() if j == 0}
    print("target", lam, "j=0", layer0, "nonzero b_ij", len(B), flush=True)
    assert max(layer0) == expected_degree and layer0[expected_degree] == 1
    assert all(B.get((24-i,27-j),0) == b for (i,j),b in B.items())
    assert all(sum(b for (i,j),b in B.items() if i+j == h) == 0 for h in range(52))
    rows = {k:expansion(B,k) for k in range(49,64)}
    counts = Counter()
    witnesses = []
    for r,u in product(range(28),range(-24,25)):
        A = shifted([at(rows[k],r*k+u) for k in range(49,63)])
        assert sum(c*14**h for h,c in enumerate(A)) == factorial(13)*at(rows[63],63*r+u)
        if not A:
            counts["identically zero"] += 1
            continue
        if min(A) >= 0:
            # Descartes: exactly zero roots in (0,infinity).
            counts["positive on open half-line by Descartes"] += 1
            continue
        P = sp.Poly.from_list(A[::-1],X,domain=sp.ZZ)
        roots = P.intervals(inf=0,eps=sp.Rational(1,4))
        counts["isolated separately"] += 1
        counts["distinct roots on closed half-line"] += len(roots)
        tests = {0,1}
        for (lo,hi), mult in roots:
            tests.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
        for x in sorted(tests):
            if P.eval(x) < 0:
                k = 49+x
                d = r*k+u
                val = sum(b*comb(d-i-k*j+13,13) for (i,j),b in B.items() if i+k*j<=d)
                assert val*factorial(13) == P.eval(x)
                witnesses.append((r,u,k,d,val))
                break
    print("window certificates:", dict(counts), "negative windows:", len(witnesses))
    print("first negative witnesses (r,u,k,d,value):", witnesses[:3])
    print("at k=49: [q^49], [q^637], [q^665] =", [rows[49][d] for d in (49,637,665)], flush=True)
```
