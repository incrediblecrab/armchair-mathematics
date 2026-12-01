```python
from functools import cache
from sympy import ZZ, Poly, Rational
from sympy.polys.rings import ring

def gamma(r, R, q, counts):
    @cache
    def G(n, j):
        if j < 0 or j > n:
            return R.zero
        if j == 0 or j == n:
            return R.one
        return G(n-1, j-1) + q**j * G(n-1, j)

    N = counts(G)
    full = (1 << (r-1)) - 1
    h = [R.one]
    for mask in range(1, full+1):
        ranks = [j for j in range(1, r) if mask & (1 << (j-1))]
        f = N[ranks[0]]
        for i, j in zip(ranks, ranks[1:]):
            f = f * G(r-i, j-i)
        h.append(f)
    for i in range(r-1):
        bit = 1 << i
        for mask in range(full+1):
            if mask & bit:
                h[mask] = h[mask] - h[mask ^ bit]
    g = [R.zero for _ in range((r-1)//2+1)]
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            k = S.bit_count()
            g[k] = g[k] + h[full ^ S]
    return g

def disc(g):
    if len(g) == 3:
        A,B,C = g
        return B**2 - 4*A*C
    A,B,C,D = g
    return B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D

def stats(P):
    if not P:
        return "zero"
    c = list(P.values())
    return dict(degree=max(map(sum,P)), terms=len(c),
                negative=sum(v < 0 for v in c), least=min(c),
                constant=P.get((0,)*P.ring.ngens,0))

R,t = ring("t", ZZ)
q = 2+t
for m in range(2,6):
    g = gamma(7, R, q, lambda G: [G(7,j)-G(m,j) for j in range(7)])
    D = disc(g)
    print("single m =", m, "gamma(q=2) =", [z.get((0,),0) for z in g],
          "disc(q=2+t):", stats(D))
    if any(v < 0 for v in D.values()):
        P = Poly(D.as_expr(), t.as_expr())
        print("  isolators in t >= 0:", P.intervals(inf=0, eps=Rational(1,1000)))

R,u,v = ring("u,v", ZZ)
a,b,p = 2+u,2+v,5+u+v
def pencil_counts(G):
    ca,cb = (1,-a,a-1),(1,-b,b-1)
    return [sum((ca[i]*cb[k]*G(6-i-k,j) for i in range(3) for k in range(3)),
                R.zero) for j in range(6)]

g = gamma(6,R,p,pencil_counts)
D = disc(g)
print("two pencils gamma(p=5,a=b=2) =", [z.get((0,0),0) for z in g])
print("disc(a=2+u,b=2+v):", stats(D))
# At fixed p, dD/da = (b-a)*slope, by symmetry.
slope = (D.diff(u)-D.diff(v)).exquo(v-u)
print("fixed-p slope divided by b-a:", stats(slope))
```
