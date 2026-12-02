```python
from math import comb, factorial, prod
from itertools import product, combinations
from time import monotonic
from decimal import Decimal, getcontext, Inexact

try:
    from gmpy2 import mpz as Z, divexact
except ImportError:
    try:
        from flint import fmpz as Z
    except ImportError:
        Z = Decimal
    def divexact(a, b):
        return a // b

def shifted(K):
    return tuple(k + 1 for k in K)

def children(K):
    L, R = K[:-1], K[1:]
    return L, shifted(R), R, shifted(L), shifted(K[1:-1])

def entry(n, B):
    # Set A=a+b=1, z=ab=B. Pair the factors indexed by h and n-h.
    c = [Z(1), Z(0), Z(0), Z(0)]
    for h in range(1, (n + 1) // 2):
        v = h * (n-h) + (n-2*h)**2 * B
        c = [v*c[t] + (n*c[t-1] if t else 0) +
             (c[t-2] if t >= 2 else 0) for t in range(4)]
    if n % 2 == 0:
        c = [(n//2)*c[t] + (c[t-1] if t else 0) for t in range(4)]
    return c

def condense(a, b, c, d, e):
    # Desnanot-Jacobi, with exact series division through degree 3 in x.
    out = []
    for t in range(4):
        v = sum(a[j]*b[t-j] - c[j]*d[t-j] for j in range(t+1))
        v -= sum(e[j]*out[t-j] for j in range(1, t+1))
        out.append(divexact(v, e[0]))
    return out

def unpack(v, w, base, degree):
    sign = -1 if v < 0 else 1
    text = format(abs(v), 'f') if Z is Decimal else str(abs(v))
    assert len(text) <= (degree+1)*w
    text = text.zfill((degree+1)*w)
    coeff, carry = [], 0
    for end in range(len(text), 0, -w):
        d = int(text[end-w:end]) + carry
        carry = int(2*d > base)
        coeff.append(sign * (d - carry*base))
    assert carry == 0
    return coeff

def run_rank(r):
    targets = {
        (s,g,h): tuple(s+j+g*(j >= r//3)+h*(j >= 2*r//3) for j in range(r))
        for s,g,h in product((1,2), (1,3,7), (1,3,7))
    }
    R = r*(r-1)//2
    Smax = R + max(map(sum, targets.values()))
    N = r-1 + max(K[-1] for K in targets.values())
    # At x=z=1 each paired factor is <= (N+1)^2. The permutation
    # expansion therefore bounds every absolute symmetric-basis coefficient.
    bound = factorial(r)*(N+1)**(Smax-r)
    w = len(str(2*bound))+1
    base = 10**w
    B = Z(base)
    if Z is Decimal:
        getcontext().prec = (Smax+8)*w
        getcontext().traps[Inexact] = True

    need = [set() for _ in range(r+1)]
    need[r].update(targets.values())
    for m in range(r, 1, -1):
        for K in need[m]:
            l, u, v, d, e = children(K)
            need[m-1].update((l,u,v,d))
            need[m-2].add(e)
    older = {(): (Z(1),Z(0),Z(0),Z(0))}
    prev = {K: entry(K[0], B) for K in need[1]}
    for m in range(2, r+1):
        now = {}
        for K in need[m]:
            l, u, v, d, e = children(K)
            now[K] = condense(prev[l], prev[u], prev[v], prev[d], older[e])
        older, prev = prev, now

    positive = zero = negative = full = rising = 0
    sample = None
    for params, K in targets.items():
        S = R+sum(K)
        # At a=0,b=1, factor (x+1)...(x+K_j-1) from column j.
        endpoint = [prod(j-i for i,j in combinations(K,2)),0,0,0]
        for k in K:
            for h in range(1,k):
                endpoint = [h*endpoint[t]+(endpoint[t-1] if t else 0)
                            for t in range(4)]
        for t, packed in enumerate(prev[K]):
            m = S-r-t
            e = unpack(packed, w, base, m//2)
            assert all(abs(v) <= bound for v in e)
            # Restore A=a+b: layer = sum_j e_j (ab)^j (a+b)^(m-2j).
            ordinary = [sum(e[j]*comb(m-2*j,p-j) for j in range(p+1))
                        for p in range(m//2+1)]
            assert ordinary[0] == endpoint[t]
            full += m+1
            positive += sum(v > 0 for v in ordinary)
            zero += ordinary.count(0)
            negative += sum(v < 0 for v in ordinary)
            rising += int(all(a < b for a,b in zip(ordinary, ordinary[1:])))
            for p,v in enumerate(ordinary):
                if v < 0:
                    print("CANDIDATE", tuple(range(r)), K,
                          "exponents", (r+t,p,m-p), "coefficient", v, flush=True)
                    return False
            if params == (1,3,7) and t == 3:
                p = m//4
                sample = (K, (r+t,p,m-p), ordinary[p])
    print("rank", r, "minors", len(targets), "layers", 4*len(targets),
          "midpoint-scan (+,0,-)", (positive,zero,negative),
          "full coefficients by symmetry", full,
          "layers strictly rising to midpoint", rising, flush=True)
    if r in (9,14):
        print("sample K, (x,a,b) exponents, coefficient:", sample, flush=True)
    return True

start = monotonic()
print("arithmetic:", Z.__name__, flush=True)
for r in range(9,15):
    before = monotonic()
    if not run_rank(r):
        break
    elapsed = monotonic()-before
    print("rank seconds", round(elapsed,2), flush=True)
    if r < 14 and monotonic()-start + 2.2*elapsed > 265:
        print("First remaining rank:", r+1, flush=True)
        break
```
