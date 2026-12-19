```python
from itertools import combinations
from math import factorial, prod
from time import monotonic
from sympy import Poly, Symbol, ZZ, primerange
from sympy.polys.densetools import dup_shift
from sympy.polys.euclidtools import dup_resultant

# Test the same five pairs for unbounded a and m, keeping only the span w bounded.
# x=m-a, t=2a+1. W_j=(x falling j)*(x+t+j rising (w-j)) is
# B_(a+j) times a positive common factor for x>=w.
# P(x,t)=sum sign_j W_j is monic in x. Since
# 2m(2m-1) B_i(m-1)=(m^2-i^2)B_i(m), A=T=0 requires
# P(x,t)=P(x-1,t)=0, including x=w where the last shifted weight is zero.

X = Symbol("X")
signs = (1, -1, -1, 1, 1)
primes = list(primerange(17, 211))
start = monotonic()

def linear(f, b):  # (X+b)*f; coefficients descending
    return [f[0]] + [v+b*u for u,v in zip(f,f[1:])] + [b*f[-1]]

def divide(f, r):
    q = [f[0]]
    for v in f[1:]:
        q.append(v+r*q[-1])
    return q[:-1], q[-1]

def basis(w, t):
    f = [1]
    for j in range(w):
        f = linear(f, t+j)
    out = [f]
    for j in range(w):
        q, rem = divide(f, -t-j)
        assert rem == 0
        f = linear(q, -j)
        out.append(f)
    return out

def signed(row, J):
    return [a-b-c+d+e for a,b,c,d,e in zip(*(row[j] for j in J))]

def interpolate(values):
    # For R in Z[t], Delta^k R(0) is divisible by k!.
    coeff = []
    k = 0
    while any(values):
        z, rem = divmod(values[0], factorial(k))
        assert not rem
        coeff.append(z)
        values = [b-a for a,b in zip(values, values[1:])]
        k += 1
    if not coeff:
        return []
    f = [coeff[-1]]
    for i in reversed(range(len(coeff)-1)):
        f = linear(f, -i)
        f[-1] += coeff[i]
    return f

def positive_admissible_roots(f):
    if len(f) == 1:
        return [], "constant"
    # No roots mod p certifies no integer roots. If inconclusive, factor over Q.
    for p in primes:
        co = [z % p for z in f]
        def isroot(r):
            y = 0
            for v in co:
                y = (y*r+v) % p
            return y == 0
        if not any(isroot(r) for r in range(p)):
            return [], "modular"
    roots = Poly.from_list(f, X, domain=ZZ).ground_roots()
    return [int(r) for r in roots if r.q == 1 and r >= 5 and int(r)%4 == 1], "factored"

for w in range(6, 17, 2):
    # Res_x(P, P(x-1,t)-P) has t-degree <= w(w-1) by the total
    # degrees w and w-1. P monic implies this equals Res_x(P,P(x-1,t)).
    D = w*(w-1)
    rows = [basis(w,t) for t in range(D+2)]
    stats = dict(shapes=0, constant=0, modular=0, factored=0, admissible_t=0,
                 admissible_x=0, identically_zero=0)
    for b,c in combinations(range(1,w,2),2):
        for d in range(c+1,w,2):
            J = (0,b,c,d,w)
            vals = []
            for row in rows:
                p = [ZZ(z) for z in signed(row,J)]
                shifted = dup_shift(p,ZZ(-1),ZZ)
                vals.append(int(dup_resultant(p,shifted,ZZ)))
            f = interpolate(vals)
            assert len(f) <= D+1
            stats["shapes"] += 1
            if not f:
                stats["identically_zero"] += 1
                print("identically zero resultant:", J, flush=True)
                continue
            # Remove exact linear factors with inadmissible t, including
            # collisions of rising and falling factors after specialization.
            for r in range(-2*w,5):
                while len(f) > 1:
                    q,rem = divide(f,r)
                    if rem:
                        break
                    f = q
            from math import gcd
            content = gcd(*f)
            ts,method = positive_admissible_roots([z//content for z in f])
            stats[method] += 1
            stats["admissible_t"] += len(ts)
            for t in ts:
                a = (t-1)//2
                p = Poly.from_list(signed(basis(w,t),J), X, domain=ZZ)
                for root in p.ground_roots():
                    if root.q != 1 or root < w or a+root < 4097 or p.eval(root-1) != 0:
                        continue
                    x = int(root)
                    m = x+a
                    weights = [prod(range(x-j+1,x+1))*prod(range(x+t+j,x+t+w)) for j in J]
                    radii = [a+j for j in J]
                    A = sum(s*v for s,v in zip(signs,weights))
                    T = sum(s*i*i*v for s,i,v in zip(signs,radii,weights))
                    assert A == T == 0
                    stats["admissible_x"] += 1
                    print("CERTIFICATE: n, radii, common-scaled B, A, T:",
                          2*m,radii,weights,A,T,flush=True)
    print("span", w, stats, "elapsed seconds", round(monotonic()-start,1), flush=True)
```
