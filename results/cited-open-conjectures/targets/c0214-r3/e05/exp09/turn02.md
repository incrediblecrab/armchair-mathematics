```python
from math import comb, factorial
from fractions import Fraction

def pfaffian(A):
    n = len(A)
    sign = prev = 1
    for i in range(0, n-2, 2):
        j = next((j for j in range(i+1, n) if A[i][j]), None)
        if j is None:
            return 0
        if j != i+1:
            A[j], A[i+1] = A[i+1], A[j]
            for row in A:
                row[j], row[i+1] = row[i+1], row[j]
            sign = -sign
        p = A[i][i+1]
        for j in range(i+2, n):
            for k in range(j+1, n):
                v = p*A[j][k] - A[i][j]*A[i+1][k] + A[i][k]*A[i+1][j]
                A[j][k], rem = divmod(v, prev)
                assert rem == 0
                A[k][j] = -A[j][k]
        prev = p
    return sign*A[-2][-1] if n else 1

def filling_count(lam, mu, t):
    if not t:
        return 0
    m, k = len(mu), len(lam)
    odd = (k-m) % 2
    n = m+k+odd
    A = [[0]*n for _ in range(n)]
    sinks = [(x, t+i-1) for i,x in enumerate(lam, 1)]
    def paths(x,y):
        return [comb(X-x+Y-y, X-x) if X >= x and Y >= y else 0
                for X,Y in sinks]

    # Cell (i,j) gives an east step from x=j-i at height i+entry.
    # A row with mu_i>0 starts at (mu_i,i). On a diagonal row,
    # omit its first east step and start at (1,i+diagonal_entry).
    # Vertex disjointness is exactly weak increase down columns.
    for i,x in enumerate(mu):
        for j,z in enumerate(paths(x,i+1), m):
            A[i][j], A[j][i] = z, -z

    # Sum the path determinants over strictly ordered free start heights.
    # K_ij = sum_{u<v} (B_ui B_vj - B_uj B_vi).
    prefix = [0]*k
    for y in range(m+1, t+k):
        B = paths(1,y)
        for i in range(k):
            row = A[m+i]
            for j in range(i+1,k):
                row[m+j] += prefix[i]*B[j] - prefix[j]*B[i]
        prefix = [a+b for a,b in zip(prefix,B)]
    for i in range(k):
        for j in range(i+1,k):
            A[m+j][m+i] = -A[m+i][m+j]
        if odd:
            A[m+i][-1], A[-1][m+i] = prefix[i], -prefix[i]
    return (-1)**(m*(m-1)//2) * pfaffian(A)

def analyze(lam,mu):
    assert all(x>y for p in (lam,mu) for x,y in zip(p,p[1:]))
    assert all(x<=y for x,y in zip(mu,lam))
    d = sum(lam)-sum(mu)
    vals = [filling_count(lam,mu,t) for t in range(d+2)]
    assert vals[:2] == [0,1]
    delta = vals
    falling = [1]
    D = factorial(d)
    scaled = [0]*(d+1)
    lin = Fraction(0)
    for k in range(d+1):
        C = delta[0]
        if k:
            assert C > 0
            lin += Fraction((-1)**(k-1)*C,k)
        w = C*(D//factorial(k))
        for j,z in enumerate(falling):
            scaled[j] += w*z
        delta = [y-x for x,y in zip(delta,delta[1:])]
        falling = [x-k*y for x,y in zip([0]+falling,falling+[0])]
    assert delta == [0] and scaled[0] == 0 and Fraction(scaled[1],D) == lin
    return d, vals[2:5], lin, [j for j in range(1,d+1) if scaled[j]<=0]

seed = ((15,14,11,10,9,5,4,3,2,1),(11,10,6,5,4))
core = ((13,12,11,9,8,7,6,5,4,3,2),(7,3,2))
assert sum(core[0])-sum(core[1]) == 68 and core[0][0] == 13

def strip(E,N):
    C = N+15
    R = C+E
    prefix = [(R-1,R)]*N + [(C-1,R)]*2
    # Translating both coordinates leaves the lengths of the core's
    # outer and inner partition rows unchanged.
    return (tuple(r-i+1 for i,(l,r) in enumerate(prefix,1))+core[0],
            tuple(l-i for i,(l,r) in enumerate(prefix,1))+core[1])

s = analyze(*seed)
assert s[1] == [10208,14832286,6215408112] and s[2] == Fraction(147571,8562829275)
c = analyze(*core)
assert c[1][:2] == [7486,15495515] and c[2] == Fraction(274649,4461857400)
print("independent path interpolation matched seed and core:", s, c, flush=True)

for E,N in [(4,3),(5,3),(4,4),(5,4),(6,5),(8,6)]:
    lam,mu = strip(E,N)
    result = analyze(lam,mu)
    assert result[0] == 68+2*N+2*(E+2)
    print("strip", (E,N), "lambda/mu", (lam,mu),
          "(d, F(2..4), F'(0), nonpositive positive degrees)", result, flush=True)
```
