```python
from functools import cache
from itertools import combinations_with_replacement, accumulate
from collections import defaultdict, Counter
from math import comb, gcd, prod
from time import monotonic

# The smallest high-rank Newton margins were at or near the untruncated
# rank. Test the remaining natural ranks 17,...,2c+sum(e) in the same box.
def rank(t):
    return 2*t[0] + sum(t[1:])

def finish(rows, r, aug):
    n = r + int(aug)
    diff = [0]*(n+1)
    for k in range(r):
        sign = (-1)**(r-k+1)
        for i,v in enumerate(rows[k]):
            diff[i] += sign*v
            diff[i+n-k] -= sign*v
    return tuple(accumulate(diff[:-1]))

def gamma(p):
    d = len(p)-1
    assert p == p[::-1]
    g = []
    for i in range(d//2+1):
        g.append(p[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g

def engine(q):
    @cache
    def G(n,k):
        if not 0 <= k <= n: return 0
        if not k or k == n: return 1
        return G(n-1,k-1) + q**k*G(n-1,k)

    @cache
    def gl(h):
        return prod(q**h-q**i for i in range(h))

    @cache
    def dis(n,a,b,z):
        return G(n,a)*G(n-a,b)*q**(a*b)*sum(
            G(a,h)*G(b,h)*gl(h)*G(n-a-b,z-h)*q**((a+b-h)*(z-h))
            for h in range(max(0,z-n+a+b),min(a,b,z)+1))

    @cache
    def traces(c):
        out = []
        for l in range(c+1):
            n = c-l
            for a in range(n+1):
                for b in range(n-a+1):
                    for z in range(n-max(a,b)+1):
                        count = G(c,l)*dis(n,*sorted((a,b,z)))
                        if count: out.append((l,n,a,b,z,count))
        return out

    @cache
    def lifts(e,n,a):
        return tuple((a+i,G(e,i)*q**((n-a)*i)) for i in range(e+1))

    @cache
    def canon(l,a,b,z):
        return (l,*sorted((a,b,z)))

    def rows(t):
        c,A,B,C = t
        weights = defaultdict(int)
        for l,n,a,b,z,w in traces(c):
            p1,p2,p3 = lifts(A,n,a),lifts(B,n,b),lifts(C,n,z)
            for i,wi in p1:
                u = w*wi
                for j,wj in p2:
                    v = u*wj
                    for k,wk in p3:
                        weights[canon(l,i,j,k)] += v*wk
        assert weights.pop(t) == 1
        R = rank(t)
        out = [[0]*(k+1) for k in range(R)]
        for s,w in weights.items():
            row = out[rank(s)]
            for j,f in enumerate(F(s)):
                row[j] += w*f
        assert out[0] == [1]
        if R > 1:
            assert out[1][0] == sum(G(c+e,1) for e in t[1:])
        return out

    @cache
    def F(t):
        R = rank(t)
        if not R: return (1,)
        p = finish(rows(t),R,True)
        assert p == p[::-1]
        return p
    return rows

def variations(values):
    signs = [z > 0 for z in values if z]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    # A normal signed subresultant chain: each division is by a positive
    # square, so the signs are those of the ordinary Sturm chain.
    a = [z//gcd(*g) for z in g]
    b = [j*a[j] for j in range(1,len(a))]
    lead, const, degs = [a[-1],b[-1]], [a[0],b[0]], [len(a)-1,len(b)-1]
    divisor = 1
    while len(b) > 1:
        n = len(b)-1
        u,v = a[-1],b[-1]
        t,uv,vv = v*a[-2]-u*b[-2],u*v,v*v
        p = [t*b[j]-vv*a[j]+(uv*b[j-1] if j else 0) for j in range(n)]
        if divisor != 1:
            assert p[-1] % divisor == 0
            p = [z//divisor for z in p]
        if not p[-1]:
            import sympy as sp
            x = sp.Symbol("x")
            f = sp.Poly.from_list(g[::-1],x,domain=sp.QQ).sqf_part()
            chain = f.sturm()
            lead = [p.LC() for p in chain]
            const = [p.nth(0) for p in chain]
            degs = [p.degree() for p in chain]
            break
        lead.append(p[-1]); const.append(p[0]); degs.append(n-1)
        divisor = vv
        a,b = b,p
    return (degs[0], variations(z*(-1)**k for z,k in zip(lead,degs)),
            variations(const), variations(lead))

start = monotonic()
stats, minima = Counter(), {}
offsets = list(combinations_with_replacement(range(4),3))
for q in (2,3,4,8):
    rows = engine(q)
    # First check all untruncated binary tensor configurations beyond rank 16.
    tops = [(c,*e) for e in offsets for c in range(2,13) if 2*c+sum(e)>16]
    for top in tops:
        R = rank(top)
        a = rows(top)
        for r in range(17,R+1):
            h = finish(a,r,False)
            g = gamma(h)
            assert all(v > 0 for v in g)
            sig = sturm(g)
            stats[r,sig] += 1
            if sig[1]-sig[2] != sig[0]:
                print("CANDIDATE",q,top,r,"H ascending",h,"gamma",g,
                      "square-free degree, variations",sig,flush=True)
                raise SystemExit
            m = len(g)-1
            for i in range(1,m):
                num = g[i]**2*i*(m-i)
                den = g[i-1]*g[i+1]*(i+1)*(m-i+1)
                if r not in minima or num*minima[r][1] < den*minima[r][0]:
                    minima[r] = num,den,(q,top,i)
            if q == 2 and top == (12,0,0,0) and r == R:
                print("full binary 2x12","gamma ascending",g,"Sturm",sig,flush=True)
    print("order completed",q,"cumulative extra tests",sum(stats.values()),
          "seconds",round(monotonic()-start,2),flush=True)
print("extra Sturm census",sorted(stats.items()))
for r,(num,den,where) in sorted(minima.items()):
    print("rank",r,"minimum normalized Newton ratio",round(num/den,9),"at",where)
```
