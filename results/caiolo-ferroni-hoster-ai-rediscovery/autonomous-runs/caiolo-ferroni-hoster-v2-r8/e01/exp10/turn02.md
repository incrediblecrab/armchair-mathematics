```python
from math import comb, factorial
from fractions import Fraction
from itertools import accumulate
import sympy as sp

M = 10
y = sp.Symbol("y")

def gammas(q):
    G = [[1]]
    for i in range(1, M+1):
        G.append([1]+[G[-1][j-1] + q**j*G[-1][j] for j in range(1,i)]+[1])
    powers = [q**k for k in range(4*M+1)]
    H = {(0,0,0): [1]}
    result = {}
    for i in range(M+1):
        for j in range(i+1):
            for d in range(3):
                r = i+j+d
                if not r:
                    continue
                a = [0]*(r+2)
                for u in range(i+1):
                    for v in range(j+1):
                        for e in range(d+1):
                            k = r-u-v-e
                            if not k:
                                continue
                            c = G[i][u]*G[j][v]*G[d][e]*powers[e*(i-u+j-v)]
                            if k % 2 == 0:
                                c = -c
                            for b,z in enumerate(H[max(u,v), min(u,v), e]):
                                w = c*z
                                a[b] += w
                                a[b+k+1] -= w
                h = list(accumulate(a))[:r+1]
                assert h.pop() == -(-1)**r and h == h[::-1]
                H[i,j,d] = h
                if i == j and i >= 2 and d == 2:
                    v = h.copy()
                    g = []
                    for l in range(i+1):
                        c = v[l]
                        g.append(c)
                        for b in range(r-2*l):
                            v[l+b] -= c*comb(r-1-2*l,b)
                    assert not any(v)
                    result[i] = g
    return result

# Every entry in h_t has q-degree <= F(t)=C(i,2)+C(j,2)+C(d,2)+d(i+j):
# F(t)-F(s)-deg N(t,s) is the sum of C(delta_a,2) plus (d-e)(i+j).
def bound(m):
    return m*m+3*m+1

samples = [gammas(q) for q in range(bound(M)+2)]

def interpolate(vals):
    newton = []
    a = vals
    for k in range(len(vals)):
        c,r = divmod(a[0],factorial(k))
        assert not r
        newton.append(c)
        a = [b-c for c,b in zip(a,a[1:])]
    p = [newton[-1]]
    for k in range(len(newton)-2,-1,-1):
        p = [newton[k]-k*p[0]]+[p[i-1]-k*p[i] for i in range(1,len(p))]+[p[-1]]
    return p

def val(p,q):
    a = 0
    for c in reversed(p):
        a = a*q+c
    return a

def shift_positive(p,T):
    # Horner translation; certify p(T+z)>0 for every real z>=0.
    a = [p[-1]]
    for c in reversed(p[:-1]):
        a = [c+T*a[0]]+[a[j-1]+T*a[j] for j in range(1,len(a))]+[a[-1]]
    return a[0] > 0 and min(a) >= 0

def simple_cut(a,b):
    # Use a small rational strictly in the middle half of the gap.
    A,B = (3*a+b)/4,(a+3*b)/4
    for den in range(1,100001):
        num = int(sp.floor(A*den))+1
        if num < B*den:
            return Fraction(num,den)
    return Fraction((a+b)/2)

def variations(s):
    s = [i for i in s if i]
    return sum(i!=j for i,j in zip(s,s[1:]))

def sturm(g):
    P = sp.Poly.from_list(g[::-1], y, domain=sp.ZZ).sqf_part()
    rows = [P,P.diff()]
    while rows[-1].degree() > 0:
        a,b = rows[-2:]
        divisor = b if b.LC() > 0 else -b
        c = (-a.prem(divisor)).primitive()[1]
        assert not c.is_zero
        rows.append(c)
    return (P.degree(),
            variations([sp.sign(b.LC())*(-1)**b.degree() for b in rows]),
            variations([sp.sign(b.TC()) for b in rows]))

for m in range(2,M+1):
    D = bound(m)
    coeff = [interpolate([s[m][k] for s in samples[:D+1]]) for k in range(m+1)]
    assert [val(p,D+1) for p in coeff] == samples[D+1][m]
    lead = [p[-1] for p in coeff]
    limit = sp.Poly.from_list(lead[::-1], y, domain=sp.ZZ)
    iso = limit.intervals(eps=sp.Rational(1,100000))
    if len(iso)!=m or any(b>=0 or n!=1 for (a,b),n in iso):
        print("limit roots need another method:",m,lead,iso,flush=True)
        continue
    cuts = [simple_cut(iso[i][0][1],iso[i+1][0][0]) for i in range(m-1)]
    tests = [coeff[0],coeff[-1]]
    for i,t in enumerate(cuts,1):
        weights = [(-1)**(m-i)*t.numerator**j*t.denominator**(m-j) for j in range(m+1)]
        tests.append([sum(w*c for w,c in zip(weights,col)) for col in zip(*coeff)])
    def good(T):
        return all(shift_positive(p,T) for p in tests)
    hi = 2
    while not good(hi):
        hi *= 2
    lo = 1
    while hi-lo>1:
        mid = (hi+lo)//2
        if good(mid):
            hi = mid
        else:
            lo = mid
    checked = 0
    for q in range(2,hi):
        if len(sp.factorint(q)) != 1:
            continue
        g = [val(p,q) for p in coeff]
        certificate = sturm(g)
        if certificate != (m,m,0):
            print("exception:",m,q,g,certificate,flush=True)
            raise SystemExit
        checked += 1
    print("m",m,"limit=binomial-squares",lead==[comb(m,k)**2 for k in range(m+1)],
          "q>=T alternating-sign certificate T",hi,"cuts",','.join(map(str,cuts)),
          "prime powers below T with Sturm (m,m,0):",checked,flush=True)
```
