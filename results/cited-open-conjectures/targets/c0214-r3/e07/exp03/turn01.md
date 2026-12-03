```python
from functools import cache
from itertools import combinations, product
from math import comb, factorial
from fractions import Fraction
from collections import Counter
import sympy as S

u, x = S.symbols("u x")
q = 1-u
mu = (9,7,5,0,0,0,0)
cases = {bits: (12,9+bits[0],7+bits[1],5+bits[2],4,2,1)
         for bits in product(range(2), repeat=3)}
top = cases[1,1,1]
r = 3
J = range(2,8)
b = {j: (mu[j-2] if j <= r+1 else 1) for j in J}

@cache
def P(j,c):
    return S.expand(sum((-1)**h * S.binomial(r+1-j,h) * q**(c-1-h)
                        for h in range(c)))

def kernel(i,j,c):
    return comb(c-b[i]+j-i,j-i) if i <= j and b[i] <= c else 0

def sign(k):
    return -1 if k % 2 else 1

@cache
def certify(expr):
    p = S.Poly(expr,u,domain=S.QQ)
    if p.is_zero:
        return "zero", 0, None
    h = p.sqf_part()
    for endpoint in (0,1):
        if h.eval(endpoint) == 0:
            h = h.exquo(S.Poly(u-endpoint,u,domain=S.QQ))
    eps = S.Rational(1,32)
    while True:
        roots = h.intervals(inf=0,sup=1,eps=eps) if h.degree() else []
        gaps = list(zip([S.S.Zero]+[v for ((_,v),_) in roots],
                        [v for ((v,_),_) in roots]+[S.S.One]))
        if all(lo < hi for lo,hi in gaps):
            break
        eps /= 2
    for lo,hi in gaps:
        witness = (lo+hi)/2
        if p.eval(witness) < 0:
            return "negative", len(roots), witness
    return "nonnegative", len(roots), None

# Threshold ideals of the skew shape are precisely the shifted diagrams
# of intermediate strict partitions, with the fixed inner cells removed.
cells = [(i,j) for i in range(7) for j in range(i+mu[i],i+top[i])]
def mask(parts):
    return sum(1 << k for k,(i,j) in enumerate(cells) if j < i+parts[i])

states = []
for k in range(3,8):
    for parts in combinations(range(12,0,-1),k):
        v = parts+(0,)*(7-k)
        if all(lo <= n <= hi for lo,n,hi in zip(mu,v,top)):
            states.append(mask(v))
states.sort(key=int.bit_count)
assert states[0] == 0 and len(set(states)) == len(states)
pred = [[i for i in range(j) if states[i] & v == states[i]]
        for j,v in enumerate(states)]
idx = {bits: states.index(mask(v)) for bits,v in cases.items()}
chains = {bits: [] for bits in cases}
row = [1]+[0]*(len(states)-1)
for h in range(1,len(cells)+1):
    row = [sum(row[i] for i in below) for below in pred]
    for bits in cases:
        chains[bits].append(row[idx[bits]])
print("interval size:",len(states),"maximum skew size:",len(cells))

stats = Counter()
for bits,L in cases.items():
    U = S.Matrix([[kernel(i,j,L[j-1]) for j in J] for i in J])
    a = S.Matrix([[P(j,L[j-1]) for j in J]]) * U.inv()
    G = {(j,c): S.expand(sign(r+1-j)*(P(j,c)-sum(
            a[i-2]*kernel(i,j,c) for i in J if i <= j)))
         for j in range(1,8) for c in range(1,L[j-1]+1)}

    for j in J:
        for c in range(b[j],L[j-1]+1):
            residual = S.expand(G[j,c]-sum(G[j-1,d] for d in range(c+1,L[j-1]+1)))
            stats["tail identities"] += 1
            if residual != 0:
                print("TAIL FAILURE:",bits,j,c,S.factor(residual))
                stats["tail failures"] += 1

    for j in range(1,8):
        m = max(0,j-r-1)
        for c in range(max(1,r+2-j),L[j-1]+1):
            lower = S.expand(u**m*G[j,c])
            upper = S.expand(u**(m+r+1-j)*q**(c+j-r-2)-lower)
            for label,poly in (("G",lower),("H-G",upper)):
                status,nroots,w = certify(poly)
                stats[label,status] += 1
                stats["interior roots of nonzero polynomials"] += nroots
                if w is not None:
                    print("SIGN FAILURE:",bits,j,c,label,"u =",w,
                          "unscaled value =",poly.subs(u,w)/w**m)

    T = sum(sign(r+i)*a[i-2] for i in range(r+2,8))
    bracket = S.expand((1+(1-2*u)*T).subs(u,1-x))
    integrand = S.Poly(q**r*u**(L[0]-r-1)*bracket.subs(x,q),u)
    integral = sum(v/(k+1) for (k,),v in integrand.terms())

    C = chains[bits]
    slope = sum(Fraction(sign(h-1)*n,h) for h,n in enumerate(C,1))
    # Recover all ordinary coefficients from the same strict chains:
    # each chain with h jumps can place them at binom(t,h) label thresholds.
    d = sum(L)-sum(mu)
    coeff = [Fraction(0)]*(d+1)
    falling = [1]
    for h in range(1,d+1):
        falling = [v-(h-1)*w for v,w in zip([0]+falling,falling+[0])]
        for k,v in enumerate(falling):
            coeff[k] += Fraction(C[h-1]*v,factorial(h))
    assert coeff[1] == slope and not any(C[d:])
    bad = [(k,v) for k,v in enumerate(coeff) if v < 0]
    print(bits,"chain slope:",slope,"integral:",integral,
          "positive coefficients:",sum(v>0 for v in coeff),"/",d,
          "negative coefficients:",bad,"F(2):",2*C[0]+C[1])
    if bits in ((0,0,0),(1,1,1)):
        print("  G_j(b_j), j=2,3,4:",[S.factor(G[j,b[j]]) for j in (2,3,4)],
              "G_5(1..4) in x=1-u:",[S.expand(G[5,c].subs(u,1-x)) for c in range(1,5)],
              "bracket:",bracket)
print("audit totals:",dict(stats))
```
