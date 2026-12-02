```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial, prod

# Independently compute core height multiplicities as Ferrers-board hit numbers.
# A copy starting at i chooses length 0,1,2 and ends at j=i+length mod 3.
# At fixed endpoint counts m, h0 is the number of paths traversing edge 0.
@cache
def hits(a, m):
    N = sum(a)
    widths = [0]*a[1] + [m[1]]*a[2] + [m[1]+m[2]]*a[0]
    r = [1] + [0]*N
    for i, w in enumerate(widths):
        for k in range(min(i+1, w), 0, -1):
            r[k] += (w-k+1)*r[k-1]
    denom = prod(factorial(v) for v in m)
    H = []
    for t in range(N+1):
        v = sum((-1)**(k-t)*comb(k,t)*r[k]*factorial(N-k)
                for k in range(t,N+1))
        assert v >= 0 and v % denom == 0
        H.append(v//denom)
    assert sum(H)*denom == factorial(N)
    return tuple((t,v) for t,v in enumerate(H) if v)

def test_hits(a):
    g = {(0,0,0): 1}
    for i in range(3):
        for _ in range(a[i]):
            nex = Counter(g)
            for h,v in g.items():
                u = list(h)
                u[i] += 1
                nex[tuple(u)] += v
                u[(i+1)%3] += 1
                nex[tuple(u)] += v
            g = nex
    N = sum(a)
    count = mixed = maxlen = 0
    for m0 in range(N+1):
        for m1 in range(N-m0+1):
            m = (m0,m1,N-m0-m1)
            s = (0,a[1]-m1,m0-a[0])
            H = hits(a,m)
            for t,v in H:
                assert g.pop(tuple(t+x for x in s)) == v
            assert H[-1][0]-H[0][0]+1 == len(H)
            # Newton inequality, stronger than plain log-concavity.
            for (i,u),(j,v),(k,w) in zip(H,H[1:],H[2:]):
                assert v*v*comb(N,i)*comb(N,k) >= u*w*comb(N,j)**2
            count += 1
            mixed += len(H) >= 3
            maxlen = max(maxlen,len(H))
    assert not g
    print("core",a,"endpoint margins",count,"with >=3 heights",mixed,
          "max heights",maxlen,flush=True)

for a in [(3,2,1),(2,1,3),(9,5,3),(17,7,4),(22,13,9)]:
    test_hits(a)

# Independently obtain actual seed Laurent coefficients by Ptolemy (2.3).
# Integer keys encode exponent vectors linearly; decode only after adding bias.
T = ((0,4),(4,8),(0,8),(0,2),(0,3),(4,6),(4,7),(8,10),(8,11))
U = tuple(1 << (7*i) for i in range(9))
bias = 64*sum(U)
def mul(P,Q):
    R = {}
    for h,v in Q.items():
        for k,w in P.items():
            n = h+k
            R[n] = R.get(n,0)+v*w
    return R

@cache
def arc(a,b):
    if a>b:
        return arc(b,a)
    if b==a+1 or (a,b)==(0,11):
        return {0:1}
    if (a,b) in T:
        return {U[T.index((a,b))]:1}
    for i,(l,r) in enumerate(T):
        if a<l<b<r or l<a<r<b:
            P = Counter(mul(arc(a,l),arc(b,r)))
            P.update(mul(arc(a,r),arc(b,l)))
            return {k-U[i]:v for k,v in P.items()}
    raise AssertionError((a,b))

@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def test_full(a,b,c):
    P = {0:1}
    for arcs,powers in [(((1,5),(5,9),(1,9)),a),
                        (((1,3),(5,7),(9,11)),b),
                        (((1,4),(5,8),(0,9)),c)]:
        for (u,v),power in zip(arcs,powers):
            for _ in range(power):
                P = mul(P,arc(u,v))
    rows = {}
    for e,v in P.items():
        q = (((e+bias) >> 28) & 127)-64
        rows.setdefault(e-q*U[4],{})[q] = v
    best = None
    ncent = 0
    for e,actual in rows.items():
        E = tuple((((e+bias) >> (7*i)) & 127)-64 for i in range(9))
        x = E[:3]
        y = E[3],E[5],E[7]
        z1,z2 = E[6],E[8]
        k = tuple(-y[i]-b[i] for i in range(3))
        s = 0,-(x[2]+a[2]-k[2]),x[1]+a[1]-k[1]
        assert x[0]==-a[0]+s[1]-s[2]+k[0]
        m = tuple(a[i]+s[i-1]-s[i] for i in range(3))
        weights = []
        expected = Counter()
        for t,g in hits(a,m):
            n = tuple(c[i]+s[i]+t for i in range(3))
            val = g*prod(C(n[i],k[i]) for i in range(3))
            val *= C(b[1]+k[1],z1+n[1])*C(b[2]+k[2],z2+n[2])
            if val:
                weights.append((n[0],val))
                for j in range(b[0]+k[0]+1):
                    expected[j-n[0]] += val*C(b[0]+k[0],j)
        assert dict(expected)==actual
        lo,hi = min(actual),max(actual)
        row = tuple(actual.get(i,0) for i in range(lo,hi+1))
        assert min(row)>0 and all(v*v>=u*w for u,v,w in zip(row,row[1:],row[2:]))
        ncent += max(0,len(row)-2)
        fixed = E[:4]+E[5:]
        score = len(weights),-max(row)
        if best is None or score > best[0]:
            best = score,fixed,weights,b[0]+k[0],lo,row
    print("Ptolemy powers",a,b,c,"terms",len(P),"03 rows",len(rows),
          "interior centers",ncent,"witness (fixed8, weights(n0,val), binomial degree, q_start, row)",
          best[1:],flush=True)

test_full((2,1,3),(0,0,0),(0,0,0))
test_full((3,2,1),(2,1,1),(1,1,1))
```
