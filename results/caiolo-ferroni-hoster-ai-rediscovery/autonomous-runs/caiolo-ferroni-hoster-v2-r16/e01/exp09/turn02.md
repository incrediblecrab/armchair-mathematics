```python
from math import comb, gcd
from collections import Counter

# B H* = (zeta^rev)^sgn, where B_st = (-1)^d (1+x+...+x^d).
# This follows by left multiplying (H*)^-1 by (zeta^rev)^sgn.
# Every upper interval above a nonzero surviving flat is a full subspace lattice.
def gaussian(q,R):
    G = [[int(j == 0) for j in range(R+1)] for _ in range(R+1)]
    for n in range(1,R+1):
        for j in range(1,n+1):
            G[n][j] = G[n-1][j-1] + q**j * G[n-1][j]
    return G

def H(N,full):
    r = len(N)-1
    h = [0]*r + [(-1)**r]
    for j in range(1,r+1):
        c = (-1)**(j+1)*N[j]
        for i,v in enumerate(full[r-j]):
            w = c*v
            for k in range(j+1):
                h[i+k] += w
    assert h.pop() == 0 and h == h[::-1]
    return h

def gamma(h):
    n = len(h)-1
    g = []
    for k in range(n//2+1):
        g.append(h[k]-sum(c*comb(n-2*i,k-i) for i,c in enumerate(g)))
    return g

# Primitive signed Euclidean remainders over Z, ascending coefficient lists.
def prim(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

def negrem(p,b):
    p = p[:]
    while len(p) >= len(b):
        a,c = p[-1],b[-1]
        d = gcd(a,c)
        u,v = abs(c)//d, a*(1 if c>0 else -1)//d
        s = len(p)-len(b)
        p = [u*x for x in p]
        for j,y in enumerate(b):
            p[s+j] -= v*y
        p = prim(p)
    return [-x for x in p]

def sequence(p,b):
    seq = [prim(p[:])]
    b = prim(b[:])
    while b:
        seq.append(b)
        b = negrem(seq[-2],b)
    return seq

def var(a):
    s = [v>0 for v in a if v]
    return sum(x!=y for x,y in zip(s,s[1:]))

def sturm(g):
    s = sequence(g,[i*g[i] for i in range(1,len(g))])
    return (len(s[-1])-1, var([p[-1]*(-1)**(len(p)-1) for p in s])
            - var([p[0] for p in s]))

def index(g,b):
    # Reduce numerator modulo denominator first (the polynomial part has no pole).
    p = prim(g[:])
    rem = [-v for v in negrem(b,p)]
    s = sequence(p,rem)
    return var([v[-1]*(-1)**(len(v)-1) for v in s])-var([v[-1] for v in s])

summary = Counter()
misses = []
for q in (2,3,5,7,11,17,31,101,1009):
    R = 22
    G = gaussian(q,R)
    full = [[1]]
    for r in range(1,R+1):
        full.append(H(G[r][:r+1],full))
        if r < 5:
            continue
        def gp(m):
            N = [G[r][j]-m*G[r-1][j]+(m-1)*G[r-2][j] for j in range(r+1)]
            return gamma(H(N,full))
        a,b = gp(1),gp(2)
        d = len(a)-1
        if (q,r)==(2,6):
            assert a==[9765,81252,78335]
        assert sturm(gamma(full[r]))==(0,d)
        assert sturm(a)==(0,d) and sturm(gp(q-1))==(0,d)
        ix = index(a,[v-u for u,v in zip(a,b)])
        summary[d,abs(ix)==d] += 1
        if abs(ix)!=d:
            misses.append((q,r,d,ix))
        if q==3 and r in (7,8,11):
            print("q,r,m",q,r,2,"gamma",b,"Sturm(gcd degree,negative roots)",sturm(b),"index",ix)
print("endpoint Sturm failures: 0")
print("counts (gamma degree,strict pencil interlacing):",sorted(summary.items()))
print("mixed-index misses:",len(misses),misses[:30])
```
