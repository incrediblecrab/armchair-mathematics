```python
from math import comb, factorial
from fractions import Fraction
from functools import cache

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def slow(s, i):
    # Choose g marks from 57, s-g-j from 17, j from 18.
    b = [comb(s, j) for j in range(s+1)]
    f = [b[j] * C(s+j, s-i) for j in range(s+1)]
    return [b[g] * sum(f[j]*b[s-g-j] for j in range(s-g+1))
            for g in range(s+1)]

def endpoint(s, i, d):
    return sum(z*C(2*s+i+g, s+g) for g,z in enumerate(d))

def weights(s, i, d):
    # X=P+aU, P=1+u(1+t). Take e copies of aU, then p copies of u(1+t).
    q = s+i
    return [(e, p, w) for e in range(q+1) for p in range(q+1)
            if (w := sum(z*C(s+g,q-e)*C(g+e,q-p)*C(s+g-q+e+p,s+g)
                         for g,z in enumerate(d)))]

def value(W, N):
    return sum(w*C(N,e)*C(2*N-e,p) for e,p,w in W if e <= N)

def newton(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b-a for a,b in zip(vals, vals[1:])]
    return out

best = None
leading_bad = []
full_bad = []
indeterminate = []
for s in range(1,201):
    ds = [slow(s,i) for i in (-1,0,1)]
    ts = [endpoint(s,i,d) for i,d in zip((-1,0,1),ds)]
    R = Fraction((s+1)**2 * ts[1]**2, s*s*ts[0]*ts[2])
    if R <= 1:
        leading_bad.append((s, R))
    if best is None or R < best[0]:
        best = R,s
    if s in (1,2,4,8,16,32,64,100,150,200):
        print("leading s, floor(10^9 R), floor(10^6 s(R-1)):",
              s, int(10**9*R), int(10**6*s*(R-1)))
    if s <= 28:
        Ws = [weights(s,i,d) for i,d in zip((-1,0,1),ds)]
        rows = [tuple(value(W,N) for W in Ws) for N in range(4*s+3)]
        for j,i in enumerate((-1,0,1)):
            co = newton([row[j] for row in rows])
            q = s+i
            assert co[2*q] == comb(2*q,q)*2**q*ts[j] and not any(co[2*q+1:])
            if s <= 2:
                print("a_i coefficients in binom(N,v):",s,i,co[:2*q+1])
        det = [m*m-l*r for l,m,r in rows]
        bd = newton(det)
        assert not any(bd[4*s+1:])
        if min(det) < 0:
            n = next(n for n,v in enumerate(det) if v<0)
            full_bad.append((s,n,rows[n]))
        if min(bd) < 0:
            indeterminate.append((s,next(v for v,x in enumerate(bd) if x<0)))
        if s <= 2:
            print("determinant coefficients in binom(N,v):",s,bd[:4*s+1])
        if s in (2,8,28):
            n=s+1
            print("sample s,N,L,M,R:",s,n,*rows[n])
    C.cache_clear()
print("leading nonpositive signs:",leading_bad)
print("least leading ratio at s =",best[1],"floor(10^12 R) =",int(10**12*best[0]))
print("negative determinants at sampled N:",full_bad)
print("s with a negative determinant Newton coefficient:",indeterminate)
```
