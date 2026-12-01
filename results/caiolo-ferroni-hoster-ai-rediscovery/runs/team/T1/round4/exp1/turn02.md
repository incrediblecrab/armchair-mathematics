```python
from math import comb
from fractions import Fraction
import sympy as sp

# Test the stronger claim that every gamma zero moves strictly toward zero
# as b increases. Its certificate is strict interlacing with gamma(A_r).
R = 45
A = [[1]]
B = []
for n in range(R + 1):
    if n:
        prev = A[-1]
        A.append([(k+1)*(prev[k] if k < len(prev) else 0)
                  + (n-k)*(prev[k-1] if k else 0) for k in range(n)])
    f = [1] + [0]*n
    for i in range(1, n+1):
        for j, a in enumerate(A[i]):
            f[j+1] += comb(n,i)*a
    B.append(f)

def gamma(f):
    n = len(f)-1
    v = f[:]
    g = []
    for k in range(n//2+1):
        g.append(v[k])
        for j in range(n-2*k+1):
            v[k+j] -= g[-1]*comb(n-2*k,j)
    assert not any(v)
    return g

def mul(f,g):
    v = [0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            v[i+j] += a*b
    return v

# For EGFs in the leg count, K_n=(-1)^n[1+x+...+x^n], B=1/K.
# The tip-containing intervals have EGF T=B(pt)*(-K'/K);
# -K'/K=1+x*A(t). At full relaxation both kinds of proper flats give
# H_N(t)=B(pt)*(integral K + (1+x*A(t))*double integral K).
M = [None]
for n in range(1,R+1):
    m = [(-1)**(n-1)]*n
    for i in range(n-1):
        ji = [1,1] if i == 0 else [0]+A[i]
        sign = (-1)**(n-2-i)*comb(n,i)
        for j,a in enumerate(ji):
            for h in range(n-i-1):
                m[j+h] += sign*a
    M.append(gamma(m))
BG = list(map(gamma,B))

def shifted_base(r):
    # Coefficient rows of (p-2)^k in G_0, computed without interpolation.
    d = (r-1)//2
    eg = gamma(A[r])
    rows = [[0]*(d+1) for _ in range(r)]
    for i in range(r):
        part = mul(BG[i], M[r-i])
        part = [comb(r,i)*a for a in part]+[0]*(d+1-len(part))
        if i == r-1:
            part = [a-b for a,b in zip(part,eg)]
        for k in range(i+1):
            c = comb(i,k)*2**(i-k)
            for j,a in enumerate(part):
                rows[k][j] += c*a
    return rows, eg

def sgn(g,t):
    n,q = t.as_numer_denom()
    n,q = int(n),int(q)
    v,h = g[-1],1
    for a in reversed(g[:-1]):
        h *= q
        v = n*v + a*h
    return (v>0)-(v<0)

z = sp.Symbol("z")
passed, failures = [], []
for r in range(7,R+1):
    rows,eg = shifted_base(r)
    d = len(eg)-1
    assert all(row[0] == (r-1)*comb(r-1,k)*2**(r-1-k)
               and row[-1] > 0 for k,row in enumerate(rows))
    if r == 7:
        assert rows[0] == [384,20612,75611,17136] and eg == [1,114,720,272]
    ep = sp.Poly.from_list(eg[::-1],z)
    for bits in (r+12,2*r+32):
        intervals = ep.intervals(eps=sp.Rational(1,2**bits))
        assert len(intervals) == d and all(m == 1 and hi < 0 for (lo,hi),m in intervals)
        bad = []
        # At successive Eulerian roots from zero outward, every base row
        # should have signs +,-,+,... at BOTH enclosing rationals.
        for j,((lo,hi),_) in enumerate(reversed(intervals)):
            want = (-1)**j
            for k,row in enumerate(rows):
                if sgn(row,lo) != want or sgn(row,hi) != want:
                    bad.append((k,j))
        if not bad:
            break
    if bad:
        failures.append((r,len(bad),bad[:4]))
    else:
        passed.append(r)
    if r in (7,13,25,35,45):
        print("r",r,"interlacing failures (row, root from zero)",bad[:6],flush=True)
    if r == 7:
        print("binary example Eulerian root enclosures",intervals)
print("strict orientation certified, all p>=2:",passed)
print("unresolved:",failures)
```
