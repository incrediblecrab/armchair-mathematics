```python
from functools import cache
import sympy as sp
from sympy.polys.rings import ring

# Work symbolically on the whole quadrant q=2+u, s=2+v.
R, u, v = ring("u,v", sp.ZZ)
Q = (2 + u, 2 + v)

@cache
def gaussian(f, n, k):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(f, n-1, k) + Q[f]**(n-k)*gaussian(f, n-1, k-1)

@cache
def extensions(f, i, c, k, e):
    if i > k or c > e:
        return R.zero
    d = (3, 4)[f]
    A = gaussian(f, d-i, k-i)
    if c:
        return A
    B = gaussian(f, d-i-1, k-i-1)
    return B if e else A-B

def rank(t):
    i, j, c = t
    return i+j-c

T = sorted(((i,j,c) for c in (0,1) for i in range(c,3+c)
            for j in range(c,4+c) if (i,j,c) != (1,1,1)), key=rank)
assert len(T) == 23
H = {}
# Write Z(z)[F,G]=z^(rank(G)-rank(F)) on comparable flats.
# K=Z(-x)^(-1) Z(-1), and bar(K)=(K-xI)/(x-1).
# Hence [(Z(-1)-x Z(-x))/(1-x)] H* = Z(-x).
# Solve its top column, keeping all seven coefficients, including degree 6.
for a in reversed(T):
    i,j,c = a
    gap = 6-rank(a)
    h = [R.zero for _ in range(7)]
    h[gap] = R.one * (-1)**gap
    for b, hb in H.items():
        d = rank(b)-rank(a)
        if d <= 0:
            continue
        k,l,e = b
        n = extensions(0,i,c,k,e)*extensions(1,j,c,l,e)
        if not n:
            continue
        weight = (-1)**(d+1)*n
        for t, coeff in enumerate(hb):
            if coeff:
                term = weight*coeff
                for m in range(t, min(t+d,6)+1):
                    h[m] = h[m]+term
    if gap:
        assert not any(h[gap:]) and h[:gap] == h[:gap][::-1]
    H[a] = h

a,b,c = H[(0,0,0)][:3]
G = (a, b-5*a, c-3*b+5*a)
D = G[1]**2 - 4*G[0]*G[2]
assert D == b*b+2*a*b+5*a*a-4*a*c

def at(p, q, s):
    return sum(int(z)*(q-2)**i*(s-2)**j for (i,j),z in p.items())

def summary(label, p):
    vals = list(map(int,p.values()))
    print(label, "bidegree", (p.degree(0),p.degree(1)), "terms", len(vals),
          "negative coefficients", sum(z<0 for z in vals),
          "min nonzero coefficient", min(vals), "constant", at(p,2,2))

for i,g in enumerate(G):
    summary("gamma"+str(i),g)
summary("D(2+u,2+v)",D)
for q,s in [(2,2),(2,3),(3,2),(2,128),(128,2)]:
    print("q,s", (q,s), "h[0:3]", tuple(at(z,q,s) for z in (a,b,c)),
          "gamma", tuple(at(z,q,s) for z in G), "D", at(D,q,s))

# If needed, split along q=s to get two coefficientwise sign certificates.
if any(z<0 for z in D.values()):
    for label,U,V in [("q>=s",u+v,v),("s>=q",u,u+v)]:
        p = sum((z*U**i*V**j for (i,j),z in D.items()), R.zero)
        summary(label,p)

# Exact fixed-q root counts and, if necessary, isolating intervals.
y = sp.Symbol("s")
for q in (2,3,4,5,7,8,16,64,256):
    coeff = [0]*(int(D.degree(1))+1)
    for (i,j),z in D.items():
        coeff[j] += int(z)*(q-2)**i
    p = sp.Poly.from_list(coeff[::-1], y, domain=sp.ZZ)  # y=s-2
    nr = p.count_roots(0,sp.oo)
    print("q",q,"distinct D-roots in s>=2:",nr)
    if nr:
        print("isolating intervals in s:",
              [((l+2,r+2),m) for (l,r),m in p.intervals(inf=0,eps=sp.Rational(1,1000))])
        for s in range(2,2001):
            if len(sp.factorint(s)) == 1 and p.eval(s-2)<0:
                print("COUNTEREXAMPLE:",q,s,tuple(at(z,q,s) for z in (a,b,c)),at(D,q,s))
                break
```
