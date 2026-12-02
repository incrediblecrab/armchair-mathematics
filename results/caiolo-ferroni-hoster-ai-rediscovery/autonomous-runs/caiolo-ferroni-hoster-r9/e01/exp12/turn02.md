```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod

# Independent check using the characteristic kernel and its incidence inverse.
blocks = [(a, b) for a in range(1, 6) for b in range(1, 7-a)]
def rank(T):
    return sum(a+b-1 for a,b in T)
types = sorted((T for k in range(6) for T in combinations_with_replacement(blocks,k)
                if rank(T) <= 5), key=lambda T: (rank(T), T))
idx = {T: i for i,T in enumerate(types)}
r = list(map(rank, types))
N = len(types)

def partitions(size):
    if size == 0:
        yield ()
        return
    for p in partitions(size-1):
        yield p + ((size-1,),)
        for i in range(len(p)):
            yield p[:i] + (p[i]+(size-1,),) + p[i+1:]

@cache
def split(a,b):
    ans = Counter()
    for p in partitions(a+b):
        shape = []
        for s in p:
            if len(s) == 1:
                continue
            l = sum(i < a for i in s)
            if not 0 < l < len(s):
                break
            shape.append((l,len(s)-l))
        else:
            ans[tuple(sorted(shape))] += 1
    return ans

# Z[i,j] counts flats of type j below one particular flat of type i.
Z = [[0]*N for _ in types]
for i,T in enumerate(types):
    f = Counter({(): 1})
    for a,b in T:
        g = Counter()
        for P,c in f.items():
            for Q,d in split(a,b).items():
                g[tuple(sorted(P+Q))] += c*d
        f = g
    for U,c in f.items():
        Z[i][idx[U]] = c
    assert Z[i][i] == 1 and not any(Z[i][i+1:])

M = [[0]*N for _ in types]
for i in range(N):
    M[i][i] = 1
    for j in range(i):
        M[i][j] = -sum(Z[i][k]*M[k][j] for k in range(j,i))

def exact_quotient(a,b):
    q,s = divmod(a,b)
    assert s == 0
    return q

def H_binomial_coeffs(x):
    # Aggregating over lower flats reverses multiplication order.
    # Thus the matrix of chi^rev is Z times the rank-reversal of M.
    h = [1]
    for i in range(1,N):
        total = 0
        for j in range(i):
            rev = sum(Z[i][k]*x**(r[k]-r[j])*M[k][j] for k in range(j,i+1))
            total += (-1)**(r[i]-r[j])*rev*h[j]
        h.append(exact_quotient(total,x-1))

    # Append the rank-six top with zeta row (c,1). Its Mobius row
    # is (-c*M,1), so the top H entry is linear in its flat counts c.
    C = Counter()
    for i,T in enumerate(types):
        weight = exact_quotient(sum(
            (-1)**(6-r[j])*M[i][j]*(x**(r[i]-r[j])-x**(6-r[j]))*h[j]
            for j in range(i+1)), x-1)
        A,B = sum(a for a,b in T),sum(b for a,b in T)
        lab = exact_quotient(factorial(A)*factorial(B),
                             prod(factorial(a)*factorial(b) for a,b in T)*
                             prod(factorial(k) for k in Counter(T).values()))
        C[A,B] += lab*weight
    return C

X = (0,2,-2,3,4,5)
H = {x:H_binomial_coeffs(x) for x in X}
G = {}
for k,g0 in H[0].items():
    e = H[-2][k]+g0
    g1 = exact_quotient(H[2][k]-243*g0+3*e,60)
    g2 = exact_quotient(2*g1-e,4)
    G[k] = (g0,g1,g2)
    for x in X:
        assert H[x][k] == g0*(1+x)**5+g1*x*(1+x)**3+g2*x*x*(1+x)
print("Direct incidence-inverse coefficients (A,B): (g0,g1,g2)")
print({k:g for k,g in sorted(G.items()) if k[0]<=k[1] and any(g)})

# A smaller sign certificate: test whether -1/4 separates the two
# gamma roots throughout the domain. Use Vandermonde to shift the basis.
S = {k:4*b-16*a-c for k,(a,b,c) in G.items()}  # -16 Gamma(-1/4)
for p,q,fixed in ((2,6,True),(3,5,True),(4,4,False)):
    coeff = {(i,j):sum(c*comb(p,A-i)*comb(q,B-j) for (A,B),c in S.items()
                        if A>=i and B>=j)
             for i in range(1 if fixed else 6) for j in range(6)}
    print("separator Newton certificate", (p,q), "fixed m", fixed,
          "coefficients", len(coeff), "range", (min(coeff.values()),max(coeff.values())),
          "constant", coeff[0,0])
    if fixed:
        print("coefficients in binom(n-q,j):", [coeff[0,j] for j in range(6)])
```
