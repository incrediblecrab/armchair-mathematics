```python
from itertools import combinations, product
from math import comb, factorial, gcd, lcm, prod
from fractions import Fraction
from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix

r, d, m = 7, 25, 8
grid = list(combinations(range(15), r))
nodes = [J for J in grid if sum(J) <= 29]
assert (len(grid), len(nodes)) == (6435, 66)

def exact(a, b):
    q, rem = divmod(a, b)
    assert not rem
    return q

def vand(J):
    return prod(v-u for u, v in combinations(J, 2))

def gaps(J):
    return (J[0],) + tuple(v-u-1 for u, v in zip(J, J[1:]))

# Row t contains n! times the monomial coefficients of the Lagrange
# cardinal polynomial at t on 0,...,n.
def interpolation(n):
    f = [1]
    for h in range(n+1):
        f = [a-h*b for a, b in zip([0]+f, f+[0])]
    rows = []
    for t in range(n+1):
        q = [0]*n + [1]
        for k in range(n, 0, -1):
            q[k-1] = f[k] + t*q[k]
        assert f[0] == -t*q[0]
        c = (-1)**(n-t)*comb(n, t)
        rows.append([c*v for v in q])
    return rows

# Shared Laplace expansions of the original consecutive-row minors.
levels = [sorted({K for J in nodes for K in combinations(J, h)})
          for h in range(r+1)]
assert levels[-1] == nodes
links = []
for h in range(1, r+1):
    ix = {K:i for i,K in enumerate(levels[h-1])}
    links.append([[(ix[K[:u]+K[u+1:]],
                    h-1+j + 21*((h-1+u) % 2)) for u,j in enumerate(K)]
                  for K in levels[h]])

wz = [row[d] for row in interpolation(50)]
wt = interpolation(d)
samples = []
for t in range(d+1):
    acc = [0]*len(nodes)
    for z, w in enumerate(wz):
        if not w:
            continue
        P = [prod(1+z*(h+(n-h)*t) for h in range(1,n))
             for n in range(21)]
        signed = P + [-v for v in P]
        v = [1]
        for layer in links:
            v = [sum(v[i]*signed[n] for i,n in row) for row in layer]
        acc = [a+w*b for a,b in zip(acc,v)]
    samples.append([exact(a, factorial(50)) for a in acc])

raw = []
for i in range(len(nodes)):
    row = [exact(sum(wt[t][p]*samples[t][i] for t in range(26)),
                 factorial(25)) for p in range(26)]
    assert row == row[::-1]
    raw.append(row[:13])

# F is symmetric in J and has degree <= 8. Use the elementary
# symmetric monomials of weighted degree <= 8 as an interpolation basis.
mons = [()]
for w in range(1,9):
    mons.extend([u+(k,) for u in mons for k in range(1,8)
                 if sum(u)+k == w and (not u or u[-1] <= k)])
assert len(mons) == 66
mi = {u:i for i,u in enumerate(mons)}
parents = [(mi[u[:-1]],u[-1]) for u in mons[1:]]
def basis(J):
    e = [1]+[0]*7
    for j in J:
        for i in range(7,0,-1):
            e[i] += j*e[i-1]
    v = [1]
    for i,k in parents:
        v.append(v[i]*e[k])
    return v

def dm(rows):
    return DomainMatrix.from_Matrix(Matrix(rows)).convert_to(ZZ)

scale = lcm(*(vand(J) for J in nodes))
V = dm([basis(J) for J in nodes])
Y = dm([[v*(scale//vand(J)) for v in row] for J,row in zip(nodes,raw)])
C, den0 = V.solve_den(Y)
assert V*C == Y*den0
den = int(den0)*scale
co = [[int(v) for v in row] for row in C.to_Matrix().tolist()]
common = gcd(abs(den), *(abs(v) for row in co for v in row))
if den < 0:
    common = -common
den //= common
cols = list(zip(*[[v//common for v in row] for row in co]))
def fnums(J):
    b = basis(J)
    return [sum(x*y for x,y in zip(b,col)) for col in cols]

for J,row in zip(nodes, raw):
    assert [exact(v*vand(J),den) for v in fnums(J)] == row
hold = (1,2,3,4,5,9,21)
assert exact(fnums(hold)[12]*vand(hold),den) == 63678399607967631321763676160
print("Interpolation verified; common denominator:", den, flush=True)

G = list(map(gaps,grid))
idx = {g:i for i,g in enumerate(G)}
F = list(map(fnums,grid))
total = list(map(sum,G))
pairs = []
for axis in range(7):
    ls = []
    for i,g in enumerate(G):
        if g[axis]:
            h = list(g)
            h[axis] -= 1
            ls.append((g[axis], i, idx[tuple(h)]))
    pairs.append(sorted(ls, reverse=True))

bs = [i for i,n in enumerate(total) if n == m]
head = [i for i,n in enumerate(total) if n < m]
assert (len(bs),len(head)) == (3003,3432)
ws = lcm(*(comb(m,k) for k in range(m+1)))
sub = []
for i in bs:
    beta = G[i]
    terms = []
    for a in product(*(range(v+1) for v in beta)):
        k = sum(a)
        terms.append((idx[a],k,(ws//comb(m,k))*prod(comb(b,x) for b,x in zip(beta,a))))
    sub.append(terms)

for p in [12]+list(range(12)):
    A = [row[p] for row in F]
    for ls in pairs:
        for order in range(1,m+1):
            for height,i,j in ls:
                if height < order:
                    break
                A[i] -= A[j]
    assert min(A[i] for i in bs) == den*105*comb(25,p)
    T = []
    for i,terms in zip(bs,sub):
        s = [0]*9
        for j,k,w in terms:
            s[k] += w*A[j]
        assert sum(v*comb(8,k) for k,v in enumerate(s)) == ws*F[i][p]
        T.append(s)
    def minima(N):
        return [min(sum(s[k]*comb(N,k-h) for k in range(h,9)) for s in T)
                for h in range(9)]
    N0 = 8
    mins = minima(N0)
    while min(mins) < 0:
        N0 += 1
        mins = minima(N0)
    worst, Jmin = min((F[i][p],grid[i]) for i in head)
    count = len(head)
    for N in range(8,N0):
        for prefix in combinations(range(N+6),6):
            J = prefix+(N+6,)
            v = F[idx[gaps(J)]][p] if N == 8 else fnums(J)[p]
            worst,Jmin = min((worst,Jmin),(v,J))
            count += 1
    print("p",p,"cutoff",N0,"head count",count,
          "min head F",Fraction(worst,den),"at",Jmin,
          "A negative/zero",sum(v<0 for v in A),sum(v==0 for v in A),
          "min tail difference",Fraction(min(mins),den*ws),flush=True)
    if p == 12:
        print("p=12 minima by difference order:",
              [str(Fraction(v,den*ws)) for v in mins],flush=True)
    if worst < 0:
        print("CANDIDATE for independent re-extraction:",Jmin,p,
              "predicted coefficient",exact(worst*vand(Jmin),den),flush=True)
        break
```
