```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction

def add(*factors):
    out = Counter()
    for f in factors:
        out.update(f)
    return out

def common(fs):
    return Counter({e: min(f[e] for f in fs) for e in set().union(*fs)})

@cache
def psi(k, top, bot):
    # Macdonald's one-letter P branching: product of b_bot/b_top on R minus C.
    old = bot + (0,) * (len(top) - len(bot))
    assert all(top[i] >= old[i] >= (top[i+1] if i+1 < len(top) else 0)
               for i in range(len(top)))
    cols = {j for u, v in zip(top, old) for j in range(v+1, u+1)}
    f = Counter()
    for i, (u, v) in enumerate(zip(top, old)):
        if u == v:
            continue
        for j in range(1, v+1):
            if j in cols:
                continue
            for shape, sign in ((old, 1), (top, -1)):
                arm = shape[i] - j
                leg = sum(w >= j for w in shape[i+1:])
                f[k*arm + leg + 1] += sign
                f[k*(arm+1) + leg] -= sign
    return f

def unpack(z, bits):
    # Balanced radix digits; the l1 bound in scan() guarantees uniqueness.
    width = bits // 8
    length = z.bit_length() // bits + 2
    raw = z.to_bytes(length*width, "little", signed=True)
    base = 1 << bits
    carry = 0
    p = []
    for i in range(0, len(raw), width):
        x = int.from_bytes(raw[i:i+width], "little") + carry
        carry = int(x >= base//2)
        p.append(x - carry*base)
    assert carry == int(z < 0)
    while p and not p[-1]:
        p.pop()
    return p

def scan(s, k):
    lam = (6*s, 2*s, 2*s)
    mu = (4*s, 4*s-2, s+1, s+1)
    F = Counter(k*(w-j) + sum(v >= j for v in lam[i+1:]) + 1
                for i, w in enumerate(lam) for j in range(1, w+1))
    F[1] -= sum(lam)  # c_lambda/(1-t)^|lambda|
    rows = []
    checksum = Fraction(0)
    for i in range(3):
        for j in range(3-i):
            d = 2-i-j
            rho = (6*s-i, 2*s-j)
            X = [(a, psi(k, rho, (a,)))
                 for a in range(max(mu[0], rho[1]), rho[0]+1)]
            Y = []
            for u in range(rho[0], lam[0]+1):
                for v in range(rho[1]+1):
                    eta = (u, 2*s, v) if v else (u, 2*s)
                    a = sum(eta)-sum(rho)
                    if a >= mu[2]-d:
                        Y.append((a, add(psi(k, lam, eta), psi(k, eta, rho))))
            if not d:
                for a, f in X:
                    for b, g in Y:
                        if (a, b) == (mu[0], mu[2]):
                            h = add(F, f, g)
                            assert sum(h.values()) == 0
                            checksum += Fraction(prod(e**m for e,m in h.items() if m>0),
                                                 prod(e**(-m) for e,m in h.items() if m<0))
            cx = common([f for _,f in X])
            cy = common([f for _,f in Y])
            # Counter subtraction takes the positive part; here all differences
            # are already nonnegative by choice of the common factor.
            X = [(a, f-cx) for a,f in X]
            Y = [(a, f-cy) for a,f in Y]
            cross = []
            for h in product(range(d+1), repeat=4):  # 13,14,23,24
                if sum(h) == d:
                    cross.append((h[0]+h[1], h[0]+h[2], sum(v>0 for v in h)))
            rows.append((d, add(F,cx,cy), X, Y, cross))

    g = common([r[1] for r in rows])
    pos = +g
    den = -g
    rows = [(d, f-g, X, Y, cross) for d,f,X,Y,cross in rows]
    paths = sum(len(X)*len(Y)*len(cross) for _,_,X,Y,cross in rows)
    # After clearing the common denominator, each path has at most M
    # binomials (including up to six Delta factors), hence l1 norm <= 2^M.
    M = sum(pos.values()) + 6 + max(
        sum(f.values()) + max(sum(h.values()) for _,h in X)
        + max(sum(h.values()) for _,h in Y) for _,f,X,Y,_ in rows)
    bits = 8*((M + paths.bit_length() + 10)//8)

    def mul_factors(z, f):
        for e, m in sorted(f.items()):
            for _ in range(m):
                z -= z << (bits*e)
        return z

    def delta(z, n):
        if n == 0:
            return z
        return ((z << bits)-z) << (bits*(n-1))

    N = [0,0,0]
    for d, f, X, Y, cross in rows:
        X = [(a, mul_factors(1, h)) for a,h in X]
        Y = [(a, mul_factors(1, h)) for a,h in Y]
        xs = {r: sum(delta(z,a-mu[0]-r) for a,z in X if a>=mu[0]+r)
              for r in range(d+1)}
        ys = {c: sum(delta(z,a-mu[2]+c) for a,z in Y if a>=mu[2]-c)
              for c in range(d+1)}
        subtotal = 0
        for r,c,h in cross:
            z = xs[r]*ys[c]
            for _ in range(h):
                z = (z << bits)-z
            subtotal += z << (bits*(d-h))
        N[d] += mul_factors(subtotal, f)

    parts = []
    for z in N:
        p = unpack(mul_factors(z, pos), bits)
        for e,m in den.items():
            for _ in range(m):
                if not p:
                    break
                assert len(p)>e
                for a in range(e,len(p)):
                    p[a] += p[a-e]
                assert not any(p[-e:]), ("inexact division",s,k,e)
                del p[-e:]
        parts.append(p)
    size = max(map(len,parts))
    for p in parts:
        p.extend([0]*(size-len(p)))
    A = list(map(sum, zip(*parts)))
    assert sum(A) == checksum and sum(parts[1]) == sum(parts[2]) == 0
    support = [u for u,c in enumerate(A) if c]
    negatives = [u for u in support if A[u]<0]
    lo, hi = support[0], support[-1]
    print("s,k",s,k,"support", (lo,hi),"holes",hi-lo+1-len(support),
          "endpoints",(A[lo],A[hi]),"negative count",len(negatives),
          "A(1)",sum(A),flush=True)
    # Among positive totals, choose the strongest relative cancellation.
    def cancelled(u):
        return sum(max(0,-p[u]) for p in parts)
    u = negatives[0] if negatives else max(
        support, key=lambda a: Fraction(cancelled(a), A[a]))
    print("  degree",u,"normalized d=0,1,2:",tuple(p[u] for p in parts),
          "sum",A[u],flush=True)

for s in (2,3,5):
    for k in (2,5,7):
        scan(s,k)
```
