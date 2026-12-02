```python
from math import comb, prod
from fractions import Fraction

# Rank bits 0,...,5 represent proper ranks 1,...,6.
W = [[0]*4 for _ in range(64)]
for S in range(32):
    if S & (S << 1):
        continue
    U = 63 ^ S
    T = U
    while True:
        W[T][S.bit_count()] += (-1)**(U.bit_count()-T.bit_count())
        if T == 0:
            break
        T = (T-1) & U

# k = support size of the last tip-free flat (0 if none);
# j = support size of the last proper flat (0 for the empty flag).
V = {(k,j): [0]*4 for j in range(7) for k in range(j+1)}
for T in range(64):
    ranks = [r for r in range(1,7) if T & (1 << (r-1))]
    for cut in range(len(ranks)+1):
        A, C = ranks[:cut], [r-1 for r in ranks[cut:]]
        k = A[-1] if A else 0
        j = C[-1] if C else k
        ways = prod(comb(b,a) for a,b in zip(A,A[1:]))
        ways *= prod(comb(b-k,a-k) for a,b in zip(C,C[1:]))
        for d in range(4):
            V[k,j][d] += ways*W[T][d]

def gamma(n,m,p,q):
    N = n+m
    e = [sum(comb(n,k-i)*comb(m,i)*p**(k-i)*q**i
             for i in range(k+1)) for k in range(7)]
    g = tuple(sum(e[k]*comb(N-k,j-k)*v[d] for (k,j),v in V.items())
              for d in range(4))
    assert g[0] == e[6]
    return g

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

for t in [(6,6,2,3),(6,60,2,300),(60,6,2,300)]:
    g = gamma(*t)
    print("tuple, gamma (ascending), discriminant:", t, g, disc(g))

# Compute ordinary power coefficients of D(6,6,2,3+y) exactly.
vals = [disc(gamma(6,6,2,3+y)) for y in range(25)]
power = [Fraction(0)]*25
basis = [Fraction(1)]
for h in range(25):
    for i,b in enumerate(basis):
        power[i] += vals[0]*b
    vals = [b-a for a,b in zip(vals,vals[1:])]
    basis = [((basis[i-1] if i else 0) - h*(basis[i] if i<len(basis) else 0))
             / (h+1) for i in range(len(basis)+1)]
assert all(c.denominator == 1 for c in power)
power = list(map(int,power))
print("shifted q-slice: degree, constant, leading, min coefficient, # nonpositive:",
      max(i for i,c in enumerate(power) if c), power[0], power[-1],
      min(power), sum(c<=0 for c in power))

# Write s_i=2+t_i for all N=n+m arms. Expand gamma in the nonnegative
# basis e_h(t_1,...,t_N) * binom(N-12,u) by two binomial identities.
P = {}
for h in range(7):
    for u in range(7-h):
        P[h,u] = tuple(
            sum(comb(12-h,j-h-u)*comb(j-h,k-h)*2**(k-h)*V[k,j][d]
                for j in range(h+u,7) for k in range(h,j+1))
            for d in range(4))

for n,m,p,q in [(6,6,2,3),(7,13,5,21),(50,6,9,10)]:
    et = [sum(comb(n,h-i)*comb(m,i)*(p-2)**(h-i)*(q-2)**i
              for i in range(h+1)) for h in range(7)]
    assert gamma(n,m,p,q) == tuple(
        sum(et[h]*comb(n+m-12,u)*v[d] for (h,u),v in P.items())
        for d in range(4))

def ev(g,r):
    a,b = r.numerator,r.denominator
    return b**3*g[0]-a*b*b*g[1]+a*a*b*g[2]-a**3*g[3]

rr = sorted({Fraction(a,b) for a in range(1,13) for b in range(1,49)})
negative = [r for r in rr if max(ev(v,r) for v in P.values()) < 0]
positive = [r for r in rr if min(ev(v,r) for v in P.values()) > 0]
pairs = [(r,s) for r in negative for s in positive if r<s]
print("min coefficients at degree 0 and 3:",
      min(v[0] for v in P.values()), min(v[3] for v in P.values()))
if pairs:
    r,s = min(pairs,key=lambda rs:sum(t.numerator+t.denominator for t in rs))
    print("universal separators -r,-s, with r,s =",r,s)
    for t in [r,s]:
        vs = [ev(v,t) for v in P.values()]
        print("rational, min/max scaled evaluations, # rows:",t,min(vs),max(vs),len(vs))
else:
    print("no common separators found")
print("compressed flag weights:", [(k,j,v) for (k,j),v in V.items() if any(v)])
```
