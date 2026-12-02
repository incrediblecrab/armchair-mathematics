```python
from math import comb, cos, pi, floor
from fractions import Fraction
import sympy as sp

def defining_kernel(n, q, A, r):
    Q = [[1]]
    for j in range(1,n+1):
        Q.append([1]+[Q[-1][i-1]+q**i*Q[-1][i] for i in range(1,j)]+[1])
    types = [(0,0)]+[(k,j) for k in range(1,r) for j in sorted(A) if k<=j]+[(r,n)]
    N = len(types)
    Z = [[0]*N for _ in types]
    M = [[0]*N for _ in types]
    for s,(k,j) in enumerate(types):
        Z[s][s] = 1
        for t in range(s+1,N):
            l,h = types[t]
            if t==N-1:
                Z[s][t] = 1
            elif l>k and h==j:
                Z[s][t] = Q[j-k][l-k]
            elif l>k and h>j:
                Z[s][t] = q**(h-l)*Q[h-k-1][l-k-1]

    # Finish the entire zeta matrix before accessing its later rows.
    for s in range(N):
        M[s][s] = 1
        for t in range(s+1,N):
            M[s][t] = -sum(M[s][u]*Z[u][t] for u in range(s,t))
    assert all(sum(Z[s][u]*M[u][t] for u in range(s,t+1))==int(s==t)
               for s in range(N) for t in range(s,N))

    H = [None]*N
    H[-1] = [1]
    for s in reversed(range(N-1)):
        k = types[s][0]
        h = [0]*(r-k)
        for t in range(s+1,N):
            if not Z[s][t]:
                continue
            d = types[t][0]-k
            K = [0]*(d+1)
            for u in range(s,t+1):
                K[types[u][0]-k] += (-1)**d*M[s][u]*Z[u][t]
            assert sum(K)==0,(s,t,K)
            c = 0
            for i in range(d):
                c -= K[i]
                for j,v in enumerate(H[t]):
                    h[i+j] += c*v
        assert h==h[::-1]
        H[s] = h
    h = H[0]
    assert h[0]==(-1)**r*M[0][-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    return h,g

def sign_at(a,t):
    v,p = a[-1],1
    for c in reversed(a[:-1]):
        p *= t.denominator
        v = t.numerator*v+p*c
    return (v>0)-(v<0)

def sturm_summary(a):
    x = sp.Symbol("x")
    p = sp.Poly.from_list(a[::-1],x)
    f = p.sqf_part()
    seq = f.sturm()
    def variations(vals):
        s = [bool(t>0) for t in vals if t]
        return sum(i!=j for i,j in zip(s,s[1:]))
    return (p.degree(), f.degree(),
            variations([t.LC()*(-1)**t.degree() for t in seq]),
            variations([t.eval(0) for t in seq]))

h,g = defining_kernel(11,2,(1,3,11),10)
assert g==[10465918298357760,180704106839239828,775696514889052777,
           894197317657483208,197977699624260619]
print("kernel checkpoint (11,2,{1,3,11},10), ascending H:",h)
print("Sturm (degree,squarefree degree,V(-inf),V(0)), H and G:",
      sturm_summary(h),sturm_summary(g),flush=True)

q,r = 65537,32
h,g = defining_kernel(32,q,(1,3,5,32),r)
ts = list(map(Fraction,["33/128","17/64","9/32","5/16","11/32","3/8","7/16",
                        "9/16","3/4","1","3/2","2","4","11"]))
sg = [sign_at(g,-q*t) for t in [Fraction(0)]+ts]+[(-1)**(len(g)-1)]
assert sg==[(-1)**j for j in range(len(g))] and min(g)>0
print("closest sampled pattern, independent kernel: signs of G(-65537*t)",sg,
      "H degree",len(h)-1,"H(-1)",sum(c*(-1)**i for i,c in enumerate(h)),flush=True)

# For fixed proper ranks T, let D(T) be the dimension of their ambient
# partial flag variety. The open echelon cell, whose nested pivot sets all
# consist of final coordinate indices, survives for every A containing n.
# Hence q^D(T) <= f(T) <= q^D(T)*(1-1/q)^(-(r-1)).
# Removing k ranks lowers D by at least k. Inclusion-exclusion bounds
# |beta(T)/q^D(T)-1| by ((q+1)/(q-1))^(r-1)-1. For i isolated omissions
# below r-1, D drops by exactly i. This controls every scaled gamma
# coefficient relative to the corresponding path matching coefficient.
def limit_threshold(r):
    R = r-1
    m = R//2
    a = [comb(R-i,i) for i in range(m+1)]
    roots = [0.25/cos(pi*i/r)**2 for i in range(1,m+1)]
    ratio = Fraction(1)
    for j,(u,v) in enumerate(zip(roots,roots[1:]),1):
        den = 1
        while floor((0.6*u+0.4*v)*den)+1 >= (0.4*u+0.6*v)*den:
            den *= 2
        t = Fraction(floor((0.6*u+0.4*v)*den)+1,den)
        terms = [c*t.numerator**i*t.denominator**(m-i) for i,c in enumerate(a)]
        f = sum((-1)**i*c for i,c in enumerate(terms))
        assert (-1)**j*f>0
        ratio = max(ratio,Fraction(sum(terms),abs(f)))
    def cert(q):
        u,v = (q+1)**R,(q-1)**R
        return (u-v)*ratio.numerator < v*ratio.denominator
    hi = 2
    while not cert(hi):
        hi *= 2
    lo = 1
    while hi-lo>1:
        mid = (hi+lo)//2
        if cert(mid):
            hi = mid
        else:
            lo = mid
    return hi

for r in (5,8,12,16,24,32,48,64,96,128):
    print("r",r,"uniform sufficient q threshold for every n,A:",limit_threshold(r))
```
