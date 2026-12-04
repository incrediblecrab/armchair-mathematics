```python
from itertools import combinations
from math import prod
from fractions import Fraction
from collections import Counter

def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def times_binomial(p, e):  # 1-q^e
    if not p:
        return []
    r = p + [0]*e
    for i, x in enumerate(p):
        r[i+e] -= x
    return trim(r)

def divide_binomial(p, e):
    if not p:
        return []
    r = p[:]
    for i in range(e, len(r)):
        r[i] += r[i-e]
    assert not any(r[-e:]), ("nonexact division", e)
    return trim(r[:-e])

def times_qint(p, h):
    if not p or h == 1:
        return p
    r = p + [0]*(h-1)
    s = 0
    for i in range(len(r)):
        s += r[i]
        if i >= h:
            s -= p[i-h]
        r[i] = s
    return r

def times_factors(p, factors):
    for h in sorted(factors):
        p = times_qint(p, h)
    return p

def at2(p):
    v = 0
    for x in reversed(p):
        v = 2*v + x
    return v

def schur_z(theta, b, bits):
    # Six-variable Schur alternant, Laplace-expanded on the three z rows.
    # Substitute z -> Q^2 z so all nine cross-denominator shifts are >= 0.
    Q = 1 << bits
    t = theta + (0,)*(6-len(theta))
    e = [i+t[5-i] for i in range(6)]
    x = [1 << (bits*j) for j in e]
    V0 = (Q-1)*(Q*Q-1)*(Q*Q-Q)
    triples = list(combinations(range(6), 3))
    V = {}
    for I in triples:
        v, rem = divmod(prod(x[j]-x[i] for i,j in combinations(I,2)), V0)
        assert rem == 0
        V[I] = v
    g = [0]*(b+1)
    for I in triples:
        u = sum(e[i] for i in I)-3
        if u > b:
            continue
        J = tuple(j for j in range(6) if j not in I)
        inversions = sum(j > i for j in J for i in I)
        sign = 1 if inversions % 2 else -1
        g[u] += (sign*V[I]*V[J]) << (2*u*bits)
    for i in range(3):
        for j in range(3):
            shift = (2+j-i)*bits
            for u in range(1,b+1):
                g[u] += g[u-1] << shift
    for u in range(b+1):
        shift = (9+2*u)*bits
        assert g[u] >= 0 and g[u] % (1 << shift) == 0
        g[u] >>= shift
    return g

def minor(n, degrees):
    # Vandermonde product of X_i-X_j, X_i=q^i+q^(n-i).
    shift, exps = 0, []
    for i,j in combinations(degrees,2):
        shift += i
        exps.extend((j-i, n-i-j))
    return shift, exps

def projection(theta, b):
    n = sum(theta)
    t = theta + (0,)*(6-len(theta))
    e = [i+t[5-i] for i in range(6)]
    pairs = list(combinations(range(6),2))
    dim, rem = divmod(prod(e[j]-e[i] for i,j in pairs),
                      prod(j-i for i,j in pairs))
    assert rem == 0
    bits = dim.bit_length()  # Each Schur coefficient in (q,z) is <= dim.
    mask = (1 << bits)-1
    g = schur_z(theta,b,bits)
    degrees = list(range(b-3,b+1))
    U = []
    for j,u in enumerate(degrees):
        v, p = g[u], []
        while v:
            p.append(v & mask)
            v >>= bits
        assert sum(p) <= dim and len(p) <= 2*n+1
        shift, exps = minor(n,degrees[:j]+degrees[j+1:])
        for h in exps:
            p = times_binomial(p,h)
        if len(U) < len(p)+shift:
            U.extend([0]*(len(p)+shift-len(U)))
        sign = (-1)**(3-j)
        for i,c in enumerate(p,shift):
            U[i] += sign*c
    U = trim(U)

    # Exact batched triangular subtraction above: for i<b, the coefficient
    # of z^u in P_i is w_(u-i) w_(n-i-u)/w_(n-2i), w_r=[r+1][r+2]/[2].
    # At u=b-3,...,b this is quadratic in X_u (w_-1=w_-2=0).
    # The four minors therefore subtract all earlier P_i simultaneously.
    # Independently check against ordinary forward subtraction at q=2.
    r = list(map(Fraction,schur_z(theta,b,1)))
    w = [((2**(i+1)-1)*(2**(i+2)-1))//3 for i in range(n+1)]
    for i in range(b):
        m = n-2*i
        c = r[i]/w[m]
        for j in range(1,b-i+1):
            r[i+j] -= c*w[j]*w[m-j]
    shift, exps = minor(n,degrees[:-1])
    assert at2(U) == r[b]*(2**shift)*prod(1-2**h for h in exps)
    return U

def run(mu, lam):
    a,b = mu
    n = a+b
    Ul, Um = projection(lam,b), projection(mu,b)
    # L uses arm+3(leg+1); Lp uses arm+1+3leg.
    L = [a-j+(6 if j<=b else 3) for j in range(1,a+1)]
    L += [b-j+3 for j in range(1,b+1)]
    Lp = [a-j+(4 if j<=b else 1) for j in range(1,a+1)]
    Lp += [b-j+1 for j in range(1,b+1)]
    shift, exps = minor(n,range(b-3,b))
    V = [0]*shift+[1]
    for h in exps:
        V = times_binomial(V,h)
    # Certify Um/V=L/Lp directly as a polynomial identity, without
    # relying on a norm formula. Hence C=L Ul/Um=Lp Ul/V.
    left, right = Counter(Lp), Counter(L)
    assert times_factors(Um,(left-right).elements()) == times_factors(V,(right-left).elements())
    C = times_factors(Ul,Lp)
    assert not any(C[:shift])
    C = C[shift:]
    for h in exps:
        C = divide_binomial(C,h)
    H = sum(h-1 for h in L)
    assert len(C) <= H+1
    C += [0]*(H+1-len(C))
    assert C == C[::-1]
    return C

jobs = []
for N in range(2,9):
    jobs.append(("A",N,(4*N+1,4*N-1),(3*N,2*N,2*N,N)))
for N in range(1,9):
    jobs.append(("B",N,(10*N,8*N),(8*N,6*N,4*N)))
for N in range(2,13):
    jobs.append(("C",N,(12*N,10*N),(11*N,6*N,3*N,2*N)))

totals = Counter()
print("family N n H support endpoints interior_zeros first_four center_mod_1000000007",flush=True)
for fam,N,mu,lam in sorted(jobs,key=lambda job:sum(job[2])):
    C = run(mu,lam)
    S = [i for i,c in enumerate(C) if c]
    neg = [i for i,c in enumerate(C) if c<0]
    totals["polynomials"] += 1
    totals["zero_polynomials"] += not S
    totals["negative_coefficients"] += len(neg)
    totals["positive_coefficients"] += len(S)-len(neg)
    totals["zero_coefficients"] += len(C)-len(S)
    if S:
        lo,hi = S[0],S[-1]
        print(fam,N,sum(mu),len(C)-1,(lo,hi),(C[lo],C[hi]),
              hi-lo+1-len(S),C[lo:lo+4],C[(len(C)-1)//2] % 1000000007,flush=True)
        if N == (2 if fam != "B" else 1):
            print("exact_center",fam,N,(len(C)-1)//2,C[(len(C)-1)//2],flush=True)
    else:
        print(fam,N,sum(mu),len(C)-1,"identically zero",flush=True)
    if neg:
        d = neg[0]
        print("CANDIDATE",mu,lam,3,d,C[d],flush=True)
print("TOTAL",dict(totals))
```
