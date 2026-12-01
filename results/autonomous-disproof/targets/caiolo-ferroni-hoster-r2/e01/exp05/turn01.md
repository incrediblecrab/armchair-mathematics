```python
from math import comb, prod

def C(m, mask):
    ranks = [r for r in range(1, 6) if mask & (1 << (r-1))]
    return prod(comb(j, i) for i, j in zip(ranks, ranks[1:] + [m]))

# Theorem 4.9: invert the flag f-vector on subsets of [5], then
# collect complements of stable subsets of [4] by cardinality.
W = [[0]*32 for _ in range(3)]
for S in range(16):
    if S & (S << 1):
        continue
    D = 31 ^ S
    for T in range(32):
        if T & D == T:
            W[S.bit_count()][T] += (-1)**(D.bit_count()-T.bit_count())

# Collect each gamma as sum_k N[k]*binom(a+b,k) + A[k]*binom(a,k).
N, A = [[[0]*6 for _ in range(3)] for _ in range(2)]
for h, row in enumerate(W):
    for T, w in enumerate(row):
        if T & 16:
            V = T ^ 16
            N[h][5] += w*C(5,V)
            A[h][5] -= w*C(5,V)
            A[h][V.bit_length()] += w*C(V.bit_length(),V)
        else:
            N[h][T.bit_length()] += w*C(T.bit_length(),T)
print("binomial coefficient rows for gamma_0,1,2; columns k=0,...,5")
print("N =", N, "\nA =", A)

def gamma(a,b):
    return tuple(sum(n*comb(a+b,k) + c*comb(a,k)
                     for k,(n,c) in enumerate(zip(nrow,arow)))
                 for nrow,arow in zip(N,A))

def delta(g):
    p,q,r = g
    return q*q-4*p*r

for a,b in [(6,2),(7,2),(6,3),(20,2),(6,20),(20,20)]:
    g = gamma(a,b)
    print((a,b), "gamma", g, "Delta", delta(g))

# Independent reconstruction at (6,2) using only the rank oracle,
# the interval Mobius recurrence, and Definitions 2.4, 2.8 and 3.1.
def rank(F):
    return min(6, min(5,(F & 63).bit_count()) + (F >> 6).bit_count())

flats = sorted((F for F in range(256)
                if all(rank(F | (1 << j)) > rank(F)
                       for j in range(8) if not F & (1 << j))), key=rank)
upper, kernel = {}, {}
for F in flats:
    upper[F] = [G for G in flats if F != G and F & G == F]
    mu = {F:1}
    for G in upper[F]:
        d = rank(G)-rank(F)
        coeff = [0]*(d+1)
        for Z,m in mu.items():
            if Z & G == Z:
                coeff[rank(Z)-rank(F)] += m
        mu[G] = coeff[d] = -sum(coeff)
        kernel[F,G] = tuple((-1)**d*c for c in coeff)
g = gamma(6,2)
evaluations = []
for x in (0,2,3,4,5,6):
    H = {255:1}
    for F in reversed(flats[:-1]):
        H[F] = 0
        for G in upper[F]:
            num = sum(c*x**i for i,c in enumerate(kernel[F,G]))
            assert num % (x-1) == 0
            H[F] += (num//(x-1))*H[G]
    assert H[0] == sum(c*x**i*(1+x)**(5-2*i) for i,c in enumerate(g))
    evaluations.append(H[0])
print("direct definition check: flats by rank", [sum(rank(F)==i for F in flats) for i in range(7)])
print("H*(0,2,3,4,5,6) evaluations:", evaluations)

# Exact bivariate Newton expansion at (6,2). Degree bounds 5 and 10
# follow from the binomial rows above, so no extrapolation is assumed.
G = {(u,v):gamma(6+u,2+v) for u in range(11) for v in range(11-u)}
def newton(d,func):
    return {(i,j):sum((-1)**(i+j-u-v)*comb(i,u)*comb(j,v)*func(G[u,v])
                      for u in range(i+1) for v in range(j+1))
            for i in range(d+1) for j in range(d+1-i)}

P = newton(10,delta)
print("Delta Newton signs (+,0,-):", tuple(sum((c>0)-(c<0)==s for c in P.values()) for s in (1,0,-1)))
print("Delta Newton min,max per total degree 0,...,10:",
      [(min(P[i,k-i] for i in range(k+1)),max(P[i,k-i] for i in range(k+1))) for k in range(11)])
print("negative Delta coefficients:", [(ij,c) for ij,c in P.items() if c<0])

# Seek a shorter certificate: a common negative test point for the
# quadratic gamma polynomial, certified over the whole parameter range.
for d in (4,3,5,6,7,8,2,9,10,12,16):
    L = newton(5,lambda g:d*g[1]-d*d*g[0]-g[2])
    if L[0,0]>0 and min(L.values())>=0:
        print("common separator t=-1/%d; Newton rows for -d^2 gamma(-1/d), outer j, inner i:" % d)
        print([[L[i,j] for i in range(6-j)] for j in range(6)])
        break
```
