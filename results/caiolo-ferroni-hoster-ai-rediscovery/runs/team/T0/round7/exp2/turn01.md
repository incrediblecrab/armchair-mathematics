```python
from functools import cache
from collections import defaultdict
from math import comb
import sympy as sp

m = sp.Symbol("m")
def P(coeffs):
    return sp.Poly.from_list(list(reversed(coeffs)), m, domain=sp.ZZ)

@cache
def stir(n, b):
    if b < 0 or b > n:
        return 0
    if n == 0:
        return int(b == 0)
    return b * stir(n-1, b) + stir(n-1, b-1)

@cache
def partitions(u, v, b, i):
    # Exactly i of the u distinguished items remain singleton blocks.
    return comb(u, i) * sum(
        (-1)**j * comb(u-i, j) * stir(u+v-i-j, b-i-j)
        for j in range(min(u-i, b-i)+1)
    )

@cache
def transitions(u, v, has_zero, b):
    out = defaultdict(int)
    for a in range(u+1):
        for c in range(v+1):
            if not has_zero and (a,c) == (1,0):
                continue
            p, q = u-a, v-c
            if p+q < b:
                continue
            for i in range(min(p,b)+1):
                n = partitions(p,q,b,i)
                if n:
                    out[((i,b-i,has_zero or a+c > 0), p+q-b)] += (
                        comb(u,a) * comb(v,c) * n
                    )
    return tuple((state,e,n) for (state,e),n in out.items())

def gamma(r,k):
    d = r-1
    N = 1 << d
    dp = [{(r-k,k,False): [1]}]
    f = [[1]+[0]*d]
    for mask in range(1,N):
        j = mask.bit_length()
        prev = mask ^ (1 << (j-1))
        cur = defaultdict(lambda: [0]*(j+1))
        for state, w in dp[prev].items():
            for new,e,n in transitions(*state,r-j):
                dest = cur[new]
                for h, wh in enumerate(w):
                    dest[h+e] += n*wh
        dp.append(cur)
        f.append([sum(w[h] for w in cur.values()) for h in range(j+1)]
                 + [0]*(d-j))
    for j in range(1,r):
        b = r-j
        whitney = [0]*r
        for z in range(j+1):
            choices = k if z == 1 else comb(r,z)
            whitney[j-z] += choices * stir(r-z,b)
        assert f[1 << (j-1)] == whitney

    # Compare every characteristic-polynomial coefficient to the known product.
    chi = [P([1])]
    for j in range(1,r):
        vec = [0]*r
        for s in range(1 << (j-1), 1 << j):
            sign = (-1)**s.bit_count()
            for h,w in enumerate(f[s]):
                vec[h] += sign*w
        chi.append(P(vec))
    chi.append(-sum(chi))
    expected = [P([1])]
    for root in [P([1,j]) for j in range(r-1)] + [P([k-r+1,r-1])]:
        expected = [expected[0]] + [
            expected[i]-root*expected[i-1] for i in range(1,len(expected))
        ] + [-root*expected[-1]]
    assert chi == expected

    beta = [w[:] for w in f]
    for j in range(d):
        bit = 1 << j
        for s in range(N):
            if s & bit:
                beta[s] = [a-b for a,b in zip(beta[s],beta[s^bit])]
    G = [P([0]) for _ in range(4)]
    for s in range(N//2):
        if not (s & (s << 1)):
            G[s.bit_count()] += P(beta[(N-1)^s])
    return G

def asc(p):
    return list(reversed(p.all_coeffs()))

for r in (7,8):
    gs = [gamma(r,k) for k in range(1,r)]
    inc = [v-u for u,v in zip(gs[0],gs[1])]
    assert all(g == [p+(k-1)*q for p,q in zip(gs[0],inc)]
               for k,g in enumerate(gs,1))
    print("r =",r,"rows=[t^0,...,t^3], m coefficients ascending")
    print("k=1:",[asc(p) for p in gs[0]])
    print("per additional mark:",[asc(p) for p in inc])
    margins = []
    for k,(A,B,C,D) in enumerate(gs,1):
        disc = B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D
        dr = disc.intervals(inf=2,eps=sp.Rational(1,100))
        drops = D.intervals(inf=2,eps=sp.Rational(1,100))
        margins.append(min(disc.shift(2).all_coeffs()))
        print("k",k,"disc degree",disc.degree(),"disc(2)",disc.eval(2),
              "disc roots m>=2",dr,"degree drops",drops,
              "min shifted gamma coefficient",
              min(min(p.shift(2).all_coeffs()) for p in (A,B,C,D)))
        if k == 1:
            vals = [p.eval(2) for p in (A,B,C,D)]
            H = [sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(vals)
                     if 0 <= j-i <= r-1-2*i) for j in range(r)]
            print("m=2 G",vals,"H*",H)
    print("min coefficient of disc(2+m) across k:",min(margins))
    for j in range(-9,6):
        p,q = 2**max(j,0),2**max(-j,0)
        polys = [sum(w*((-p)**i*q**(3-i)) for i,w in enumerate(g)).shift(2)
                 for g in gs]
        lo = min(min(w.all_coeffs()) for w in polys)
        hi = max(max(w.all_coeffs()) for w in polys)
        if lo > 0 or hi < 0:
            print("cut", -sp.Rational(p,q),"sign", "+" if lo>0 else "-",
                  "min signed shifted coefficient",lo if lo>0 else -hi)
```
