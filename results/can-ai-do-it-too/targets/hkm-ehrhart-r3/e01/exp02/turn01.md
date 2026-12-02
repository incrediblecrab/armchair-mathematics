```python
from fractions import Fraction
from functools import cache
from math import comb, lcm
from collections import Counter
import sympy as S

X = S.symbols("X")
XP = S.Poly(X, X, domain=S.ZZ)

@cache
def B(a, s, h):
    u, v = (s+h)//2, (s-h)//2
    return sum((-1)**j * comb(a-1, j) * comb(a-1+u-j, a-1)
               * comb(a-1+v-j, a-1) for j in range(min(v, a-1)+1))

def H(a, b, s):
    return sum((1 if h == 0 else 2)*B(a,s,h)*B(b,s,h)
               for h in range(s+1))

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(F):
    seq = [F, F.diff()]
    while seq[-1].degree() > 0:
        D = seq[-1]
        # Positive leading coefficient makes prem a positive multiple of rem.
        r = seq[-2].prem(D if D.LC() > 0 else -D)
        assert not r.is_zero
        seq.append(-r.primitive()[1])
    return seq

@cache
def graph(a, b):
    d = a+b-1
    n, p = divmod(d, 2)
    # H(s) = (2s+1)^p Q(-(2s+1)^2); on R the argument of Q is 4 Im(s)^2.
    nodes = [-(2*s+1)**2 for s in range(n+1)]
    c = [Fraction(H(a,b,s), (2*s+1)**p) for s in range(n+1)]
    assert H(a,b,1) == 1+2*a*b
    for j in range(1, n+1):
        for i in range(n, j-1, -1):
            c[i] = (c[i]-c[i-1])/(nodes[i]-nodes[i-j])
    coef = [c[n]]
    for i in reversed(range(n)):
        coef = ([c[i]-nodes[i]*coef[0]]
                + [u-nodes[i]*v for u,v in zip(coef,coef[1:])]
                + [coef[-1]])
    s = n+1
    assert (2*s+1)**p * sum(v*(-(2*s+1)**2)**j
                              for j,v in enumerate(coef)) == H(a,b,s)
    den = lcm(*(v.denominator for v in coef))
    Q = S.Poly.from_list([int(v*den) for v in reversed(coef)], X,
                         domain=S.ZZ).primitive()[1]
    assert Q.degree() == n
    center = p
    while Q.TC() == 0:
        Q = Q.exquo(XP)
        center += 2
    chains = []
    for F, mult in Q.sqf_list()[1]:
        seq = sturm(F)
        v0 = variations(T.TC() for T in seq)
        vi = variations(T.LC() for T in seq)
        chains.append((mult, seq, v0, vi))
    npos = sum(k*(v0-vi) for k,seq,v0,vi in chains)
    intervals = Q.intervals(inf=0, eps=S.Rational(1,1024))
    assert sum(k for ab,k in intervals) == npos
    return d, center, Q, chains, npos, intervals

def ordered(A, B):
    merged = sorted([(l,r,k,0) for (l,r),k in A[5]]
                    + [(l,r,0,k) for (l,r),k in B[5]])
    if all(u[1] < v[0] for u,v in zip(merged,merged[1:])):
        return merged
    joint = S.intervals([A[2].as_expr(), B[2].as_expr()],
                        inf=0, strict=True, eps=S.Rational(1,1024))
    return [(l,r,counts.get(0,0),counts.get(1,0))
            for (l,r),counts in joint]

def count_at(G, q):
    d,center,Q,chains,npos,_ = G
    t = 4*q*q
    root = Q.eval(t) == 0
    vq = [variations(T.eval(t) for T in seq) for k,seq,v0,vi in chains]
    cnt = npos+center+sum(k*(v0-v) for (k,seq,v0,vi),v in zip(chains,vq))
    return cnt, root, [(k,v0,v,vi) for (k,seq,v0,vi),v in zip(chains,vq)]

def witness(A, B, target):
    # Find a rational nonroot cut with these cumulative counts.
    lo, hi = S.Integer(0), S.Integer(1)
    while count_at(A,hi)[0]+count_at(B,hi)[0] <= sum(target):
        hi *= 2
    for _ in range(1000):
        q = (lo+hi)/2
        a,ra,va = count_at(A,q)
        b,rb,vb = count_at(B,q)
        if not (ra or rb) and (a,b) == target:
            return str(q), (a,b), va, vb
        if a+b <= sum(target):
            lo = q
        else:
            hi = q
    raise ArithmeticError("cut isolation failed")

summary = Counter()
first = {}
for m in range(6,31):
    row = []
    for e in range(3):
        a,b = m+e,m
        A = graph(*sorted((a,b)))
        D = graph(*sorted((a-1,b)))
        if any(2*G[4]+G[1] != G[0] for G in (A,D)):
            status = "off-line"
            key = (e,status)
            if key not in first:
                first[key] = (a,b,[(G[0],G[1],G[4],
                                    [(k,v0,vi) for k,seq,v0,vi in G[3]])
                                   for G in (A,D)])
        else:
            ca,cd = A[4]+A[1],D[4]+D[1]
            strict = max(A[1],D[1]) <= 1 and not (A[1] and D[1])
            bad = None if ca-cd in (0,1) else (ca,cd)
            for l,r,ka,kd in ordered(A,D):
                strict &= ka+kd == 1
                ca,cd = ca+ka,cd+kd
                if bad is None and ca-cd not in (0,1):
                    bad = (ca,cd)
            assert (ca,cd) == (A[0],D[0])
            status = ("strict" if strict else "weak-only") if bad is None else "crossing"
            key = (e,status)
            if bad is not None and key not in first:
                first[key] = (a,b,A[0],D[0],witness(A,D,bad))
        summary[e,status] += 1
        row.append(status)
    print("m",m,"e=0,1,2:",*row,flush=True)
print("totals",sorted(summary.items()))
print("first failures (Sturm entries: multiplicity,V(0),[V(4q^2),]V(+infty))",first)
print("distinct graphs",graph.cache_info().currsize)
```
