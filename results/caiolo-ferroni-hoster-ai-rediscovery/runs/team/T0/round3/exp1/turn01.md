```python
from functools import cache
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import sympy as sp

t, z = sp.symbols("t q")
Q = sp.Poly(z, z, domain=sp.ZZ)

@cache
def B(s, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return B(s, n-1, k-1) + s**k * B(s, n-1, k)

def gamma(a, b, p, q):
    d = a+b-1
    by_rank = [[(0, 0)]] + [
        [(k-j, j) for j in range(1, b+1) if 0 <= k-j <= a]
        for k in range(1, d+1)
    ]
    edges = {}
    for k in range(d):
        for i, j in by_rank[k]:
            for l in range(k+1, d+1):
                edges[i,j,l] = [
                    ((I,J), B(q,a-i,I-i) *
                     (B(p,b-j,J-j) - int(j == 0 and J == 1)) *
                     q**((a-I)*(J-j)))
                    for I,J in by_rank[l] if I >= i and J >= j
                ]
    end = [{(0,0): 1}]
    f = [1]
    for m in range(1, 1 << d):
        k = m.bit_length()
        prev = m ^ (1 << (k-1))
        v = {}
        for (i,j), c in end[prev].items():
            for ij, w in edges[i,j,k]:
                v[ij] = v.get(ij, 0) + c*w
        end.append(v)
        f.append(sum(v.values()))
    h = f.copy()
    for k in range(d):
        bit = 1 << k
        for m in range(1 << d):
            if m & bit:
                h[m] -= h[m ^ bit]
    G = [0]*(d//2+1)
    for S in range(1 << (d-1)):
        if not (S & (S << 1)):
            G[S.bit_count()] += h[((1 << d)-1) ^ S]
    return G

def expand_H(G, d):
    return [sum(c*comb(d-2*i, k-i) for i,c in enumerate(G)
                if 0 <= k-i <= d-2*i) for k in range(d+1)]

def variations(seq):
    s = [1 if v > 0 else -1 for v in seq if v != 0]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(P):
    g = P.exquo(P.gcd(P.diff()))
    seq = g.sturm()
    V = (variations([s.LC()*(-1)**int(s.degree()) for s in seq]),
         variations([s.eval(0) for s in seq]),
         variations([s.LC() for s in seq]))
    return int(g.degree()), V

cal = gamma(2,3,2,2)
assert cal == [630,2938,858]
print("Calibration G,H:", cal, expand_H(cal,4), flush=True)

counts = Counter()
mins = {}
rank5 = {}
bad = []
for a,b,p,e in product(range(2,5), range(3,6), (2,3,5), range(1,9)):
    par = (a,b,p,e)
    d = a+b-1
    G = gamma(a,b,p,p**e)
    assert min(G) > 0
    P = sp.Poly.from_list(G[::-1], t, domain=sp.ZZ)
    n, V = sturm(P)
    neg, pos = V[0]-V[1], V[1]-V[2]
    counts[d+1, int(P.degree()), n, neg, pos] += 1
    if neg != n:
        bad.append((par,G,expand_H(G,d),n,V))
    R,i = min((Fraction(G[j]**2,G[j-1]*G[j+1]),j)
              for j in range(1,len(G)-1))
    rec = (R,par,i)
    if d+1 not in mins or rec < mins[d+1]:
        mins[d+1] = rec
    if (a,b) == (2,3):
        rank5[p,e] = R/4

print("Counts (rank,deg G,deg squarefree,negative,positive):", sorted(counts.items()))
print("Hits:",len(bad),bad[:1])
for r,(R,par,i) in sorted(mins.items()):
    print("rank/min adjacent ratio/parameters/index:",r,R,par,i)
for p in (2,3,5):
    rs = [rank5[p,e] for e in range(1,9)]
    print("rank5 p, b_gamma^2/(4ac) at e=1,8, strictly increasing/decreasing:",
          p,rs[0],rs[-1], all(x<y for x,y in zip(rs,rs[1:])),
          all(x>y for x,y in zip(rs,rs[1:])))

if not bad:
    for p in (2,3,5):
        A,C1,C2 = gamma(2,3,p,Q)
        D = C1**2 - 4*A*C2
        assert [f.eval(p) for f in (A,C1,C2)] == gamma(2,3,p,p)
        print("p =",p, "G coefficients factored:",
              [sp.factor(f.as_expr()) for f in (A,C1,C2)])
        print("D factors:", D.factor_list())
        print("D real isolators with multiplicities:",D.intervals(eps=sp.Rational(1,16)))
        print("D(p^2), min coeff D(p^2+y):", D.eval(p*p),
              min(D.shift(p*p).all_coeffs()), flush=True)
```
