```python
from functools import cache
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

# Independent kernel inversion, with polynomial coefficients in u=q-2.
R,u = ring("u", ZZ)
q = u+2
zero,one = R.zero,R.one

@cache
def gb(n,k):
    if not 0 <= k <= n: return zero
    if k in (0,n): return one
    return gb(n-1,k-1)+q**k*gb(n-1,k)

def initial(d):
    return [zero]*d+[one]

def subtract(a,m,b,d):
    # Subtract m*(1+x+...+x^d)*b.
    if not m: return
    for i,c in enumerate(b):
        v = m*c
        if v:
            for j in range(d+1):
                a[i+j] -= v

# U=(H*)^sgn. With B=(x*zeta^rev-zeta)/(x-1), the definitions give
# (zeta^rev)*(-bar(chi^rev))=B, hence B*U=zeta^rev.
# B_st=1+x+...+x^rho_st including its diagonal.
@cache
def pg(d):
    a = initial(d)
    for k in range(1,d+1):
        subtract(a,gb(d,k),pg(d-k),k)
    return tuple(a)

@cache
def fiber(r,T,j):
    # Upper interval of a nonzero j-space projecting onto this direction.
    a = initial(r-j)
    for k in range(j+1,r+1):
        same = gb(4-j,k-j)
        subtract(a,gb(r-j,k-j)-same,pg(r-k),k-j)
        if k<=4 and T>>(k-1)&1:
            subtract(a,same,fiber(r,T,k),k-j)
    return tuple(a)

def vertex(r,T):
    # Deterministic weakly ranked subposet: in every adjustable fiber,
    # keep ambient projection-one flats exactly in the ranks of T.
    N = (q-1)**(r-4)
    D = gb(r-3,1)
    a = initial(r)
    for k in range(1,r+1):
        single = gb(4,k)-gb(3,k)
        multi = gb(r,k)-gb(3,k)-D*single
        subtract(a,multi,pg(r-k),k)
        if k<=4:
            subtract(a,(D-N)*single,fiber(r,15,k),k)
            if T>>(k-1)&1:
                subtract(a,N*single,fiber(r,T,k),k)
    H = [(-1)**r*v for v in a]
    assert not H[-1] and H[:-1] == H[-2::-1]
    n = r-1
    g = []
    for i in range(n//2+1):
        g.append(H[i]-sum((comb(n-2*j,i-j)*g[j] for j in range(i)),zero))
    return g

def val(p,k):
    return sum(int(a)*k**i for (i,),a in p.items())

def summarize(label,ps):
    degrees = [int(p.degree()) for p in ps]
    coeffs = [[int(p.get((i,),0)) for i in range(d+1)] for p,d in zip(ps,degrees)]
    print(label,"degree range",min(degrees),max(degrees),
          "min ordinary coefficient through individual degree",min(map(min,coeffs)),
          "min at q=2",min(a[0] for a in coeffs))
    worst = [T for T,p in enumerate(ps) if
             all(all(c>=0 for c in (z-p).values()) for z in ps)]
    print("  coefficientwise minimizing statuses:",worst)
    assert all(min(a)>=0 and a[0]>0 for a in coeffs)

for r in (6,7):
    G = [vertex(r,T) for T in range(16)]
    print("rank",r,"empty and full at q=3:",[tuple(val(p,1) for p in G[T]) for T in (0,15)])
    for i in range(len(G[0])):
        summarize("gamma[%d]"%i,[g[i] for g in G])
    z = q-1
    if r==6:
        summarize("2zB-5A-z^2 C",[2*z*b-5*a-z*z*c for a,b,c in G])
        A,B,C = [(s+t) for s,t in zip(G[0],G[15])]
        print("twice half-empty/half-full gamma leading terms in q:",
              [(int(p.degree()),int(p.LC)) for p in (A,B,C)])
    else:
        summarize("-27 Gamma(-z/3)",[-27*a+9*z*b-3*z**2*c+z**3*d for a,b,c,d in G])
        summarize("8 Gamma(-3z/2)",[8*a-12*z*b+18*z**2*c-27*z**3*d for a,b,c,d in G])
```
