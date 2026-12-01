```python
from functools import cache
from itertools import combinations
from math import comb
from collections import Counter
import sympy as S

pairs = (3, 12, 48, 192)
forbidden = {a | b for a, b in combinations(pairs, 2)} - {48 | 192}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in forbidden]
rank = [max((b & f).bit_count() for b in bases) for f in range(256)]
flats = [f for f in range(256) if all(rank[f | (1 << j)] > rank[f]
         for j in range(8) if not (f >> j) & 1)]
typ = {f: (5 if rank[f] == 4 else 4 if f.bit_count() > rank[f] else rank[f])
       for f in flats}
rk = (0, 1, 2, 3, 3, 4)

@cache
def mu(f, g):
    return 1 if f == g else -sum(mu(f, h) for h in flats
                                 if f & h == f and h & g == h and h != g)

W = {}
for g in flats:
    row = tuple(sum(abs(mu(f, g)) for f in flats if f & g == f and typ[f] == s)
                for s in range(6))
    assert W.setdefault(typ[g], row) == row
print("Vamos flat counts and Mobius rows:", sorted(Counter(typ.values()).items()), W)
assert W[4:] == {} if False else (W[4] == (3,8,6,0,1,0) and W[5] == (30,100,110,36,5,1))

@cache
def gamma(q):
    G = [[1]]
    for i in range(1, 10):
        p = G[-1]
        G.append([1] + [p[a-1] + q**a*p[a] for a in range(1, i)] + [1])
    P = {}
    for i in range(10):
        for t in range(6):
            h = [0] * max(1, i + rk[t])
            h[0] = q**comb(i, 2) * W[t][0]
            for a in range(i+1):
                m = G[i][a] * q**comb(i-a, 2)
                for s, w in enumerate(W[t]):
                    d = i-a+rk[t]-rk[s]
                    if not w or d < 2:
                        continue
                    for j, c in enumerate(P[a,s]):
                        v = m*w*c
                        for b in range(1, d):
                            h[j+b] += v
            assert h == h[::-1]
            P[i,t] = h
    h = P[9,5][:]
    g = []
    for k in range(7):
        c = h[k]
        g.append(c)
        for j in range(13-2*k):
            h[j+k] -= c * comb(12-2*k, j)
    assert not any(h) and g[0] == 30*q**36
    return tuple(g)

z = S.Symbol("z")
def sturm(g):
    f = S.Poly.from_list(list(reversed(g)), z, domain=S.ZZ)
    u = f.sqf_part()
    chain = [u, u.diff()]
    while chain[-1].degree() > 0:
        b = chain[-1]
        r = -chain[-2].prem(b if b.LC() > 0 else -b)
        assert not r.is_zero
        chain.append(r.primitive()[1])
    def var(seq):
        signs = [int(S.sign(c)) for c in seq if c != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (u.degree(), var([p.LC()*(-1)**p.degree() for p in chain]),
            var([p.TC() for p in chain]), var([p.LC() for p in chain]))

pp = {2**16}
for p in S.primerange(2, 129):
    q = int(p)
    while q <= 128:
        pp.add(q)
        q *= int(p)
outcomes = Counter()
for q in sorted(pp):
    result = sturm(gamma(q))
    outcomes[result] += 1
    if result[1] - result[2] != result[0]:
        print("HIT: q, Gamma ascending, (square-free degree,V(-inf),V(0),V(+inf)):",
              q, gamma(q), result)
        break
else:
    print("Prime powers <=128 and 65536; exact Sturm outcomes:", outcomes)
print("q=2 Gamma ascending:", gamma(2), flush=True)

# Interpolate an integer polynomial in y=q-2 from values at consecutive y=0,1,...
def interpolate(values):
    dif = list(values)
    newton = []
    fac = 1
    while dif:
        k = len(newton)
        fac *= max(k, 1)
        c, rem = divmod(dif[0], fac)
        assert rem == 0
        newton.append(c)
        dif = [b-a for a, b in zip(dif, dif[1:])]
        if not any(dif):
            break
    p = [newton[-1]]
    for k in reversed(range(len(newton)-1)):
        p = ([newton[k]-k*p[0]] +
             [p[j-1]-k*p[j] for j in range(1,len(p))] + [p[-1]])
    return p

def ev(p, y):
    v = 0
    for c in reversed(p):
        v = v*y+c
    return v

# Every q-degree is <=36: a(i-a)+binom(i-a,2)+binom(a,2)=binom(i,2).
C = [interpolate([gamma(q)[k] for q in range(2,39)]) for k in range(7)]
assert tuple(ev(c, 71) for c in C) == gamma(73)
print("Gamma coefficient (q-degree, leading coefficient):", [(len(c)-1,c[-1]) for c in C])

def det(A):
    A = [r[:] for r in A]
    n, sign, prev = len(A), 1, 1
    for j in range(n-1):
        if not A[j][j]:
            k = next((k for k in range(j+1,n) if A[k][j]), None)
            if k is None:
                return 0
            A[k], A[j] = A[j], A[k]
            sign = -sign
        pivot = A[j][j]
        for i in range(j+1,n):
            a = A[i][j]
            for k in range(j+1,n):
                A[i][k] = (pivot*A[i][k]-a*A[j][k]) // prev
        prev = pivot
    return sign*A[-1][-1]

# Signed principal subresultant of index 6-k of Gamma and its derivative.
def signed_psc(g, k):
    f = g[::-1]
    fp = [f[i]*(6-i) for i in range(6)]
    n = 2*k-1
    rows = [([0]*i+c+[0]*n)[:n]
            for c, count in ((f,k-1),(fp,k)) for i in range(count)]
    return (-1)**comb(k,2)*det(rows)

def signature(p):
    return (len(p)-1, sum(c>0 for c in p), sum(c==0 for c in p),
            sum(c<0 for c in p))

print("Gamma leading coefficient in z: (degree, #positive, #zero, #negative) in q-2:",
      signature(C[6]))
for k in range(1,7):
    bound = 36*(2*k-1)
    vals = [signed_psc([ev(p, y) for p in C], k) for y in range(bound+1)]
    R = interpolate(vals)
    assert ev(R, bound+3) == signed_psc(gamma(bound+5), k)
    print("signed PSC index", 6-k, "in q-2:", signature(R),
          "leading coefficient:", R[-1], flush=True)
```
