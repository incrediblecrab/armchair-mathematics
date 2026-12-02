```python
from functools import cache
from itertools import product
from math import prod
from fractions import Fraction
from sympy import ZZ
from sympy.polys.rings import ring

types = sorted((t for t in product(range(6), repeat=3) if 1 <= sum(t) <= 5), key=sum)
stable = [s for s in range(16) if not s & (s << 1)]
weight = [
    tuple(sum((-1)**(5-i-m.bit_count()) for s in stable
              if not s & m and s.bit_count() == i) for i in range(3))
    for m in range(32)
]

def gaussian(q):
    @cache
    def G(n,d):
        if not 0 <= d <= n:
            return 0
        if d == 0 or d == n:
            return 1
        return G(n-1,d) + q**(n-d)*G(n-1,d-1)
    return G

def local_weights(q):
    G = gaussian(q)
    ends, W = {}, {}
    for t in types:
        A,B,C = t
        bit = 1 << (sum(t)-1)
        f = {bit: 1}
        for (u,v,k), fb in ends.items():
            if u>A or v>B or k>C or u+v+k>=sum(t):
                continue
            n = G(A,u)*G(B,v)*G(C,k)*q**((C-k)*(u+v))
            for m, a in fb.items():
                f[bit|m] = f.get(bit|m,0) + n*a
        ends[t] = f
        W[t] = tuple(sum(a*weight[m][i] for m,a in f.items()) for i in range(3))
    return W

def disc(g):
    a,b,c = g
    return b*b-4*a*c

R,Q,T = ring("Q,T",ZZ)
q = Q+2
G = gaussian(q)
W = local_weights(q)
den = q**10 * prod(q**j-1 for j in range(1,6))

def symmetric(lower):
    # z=q^h=q^lower+T. Clear all top-count denominators with den.
    z = q**lower+T
    P = [prod((z-q**j for j in range(d)), start=R.one) for d in range(6)]
    g = [den*w for w in weight[0]]
    for (u,v,k), w in W.items():
        r = u+v+k
        exponent = r*(r-1)//2 - u*v
        n = (q**(10-exponent) * G(r,k)*G(r-k,u)
             * prod((q**j-1 for j in range(r+1,6)),start=R.one)
             * P[k]*P[u]*P[v]*z**(u+v))
        for i in range(3):
            g[i] += n*w[i]
    D = disc(g)
    print("q=2+Q, z=q^%d+T:" % lower,
          "cleared D bidegree", (D.degree(Q),D.degree(T)), "terms",len(D),
          "negative",sum(v<0 for v in D.values()),
          "least nonzero",min(D.values()),"constant",D.get((0,0),0), flush=True)
    if lower==3:
        den2 = int(den[(0,0)])
        assert tuple(int(p[(0,0)]) for p in g) == tuple(
            den2*x for x in (15777792,181407424,175440632))
    return D

D = symmetric(3)
if min(D.values()) < 0:
    for h in (3,4):
        # Substitute T=q^h-q^3 in the same polynomial.
        val = sum(c*Q**i*(q**h-q**3)**j for (i,j),c in D.items())
        print("h =",h,"negative q-shift coefficients",sum(c<0 for c in val.values()),
              "constant",val.get((0,0),0),flush=True)
    symmetric(5)

# Check asymmetric dimensions too. A and B are quotient dimensions
# outside the common C-space; the two original dimensions are A+C,B+C.
dims = tuple(range(1,11))+(16,32)
trials = bad = 0
best = None
for q in (2,3,4,5,8,16,64,256):
    G = gaussian(q)
    W = local_weights(q)
    for C in dims[1:]:
        for A in dims:
            for B in dims:
                if B<A or A+B+C<6:
                    continue
                g = list(weight[0])
                for (u,v,k),w in W.items():
                    if u>A or v>B or k>C:
                        continue
                    n = G(A,u)*G(B,v)*G(C,k)*q**((C-k)*(u+v))
                    for i in range(3):
                        g[i] += n*w[i]
                assert min(g)>0
                d = disc(g)
                trials += 1
                bad += d<0
                b2 = g[1]**2
                if best is None or d*best[1]<best[0]*b2:
                    best = (d,b2,(q,A,B,C),tuple(g))
print("asymmetric grid trials",trials,"negative",bad,
      "minimizer (q,A,B,C)",best[2],"gamma",best[3],
      "D/gamma1^2",Fraction(best[0],best[1]))
```
