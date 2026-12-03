```python
from math import comb
from fractions import Fraction
import numpy as np

def transfer(p,q,n,y,s):
    # y+s=1. The current occupied diagonal has m+1 cells;
    # V has one entry for each omitted column of an m-by-(m+1) matrix.
    V = [1]
    for k in range(n-1,-1,-1):
        u,v = (p>>k)&1,(q>>k)&1
        m = len(V)-1
        if (u,v)==(0,1):
            V = [y*s*(b+c) for b,c in zip([0]+V,V+[0])]
        elif (u,v)==(0,0):
            W = [s*b for b in V[:-1]] + V[-1:]
            V = [y*(b+c) for b,c in zip(W,[0]+W)]
        elif (u,v)==(1,1):
            W = V[:1] + [y*b for b in V[1:]]
            V = [s*(b+c) for b,c in zip(W,W[1:]+[0])]
        elif m:
            W = [s*V[0]] + [y*s*b for b in V[1:-1]] + [y*V[-1]]
            V = [b+c for b,c in zip(W,W[1:])]
        else:
            return V[0] if (p^q)&((1<<k)-1)==0 else 0
    return sum(V)

def exact_sylvester(n):
    from time import monotonic
    start = monotonic()
    K = 2*n
    d = 1<<n
    rows = np.arange(d)
    drop = np.array([m^(1<<(m.bit_length()-1)) if m else 0 for m in range(d)])
    B = np.zeros((d,d),dtype=np.int64)
    B[rows,drop] = 1
    co = []
    for j in range(K,-1,-1):
        co.append(B.copy())
        for k in range(n):
            b = 1<<k
            T = B.reshape(-1,2*b,d)
            T[:,0] += T[:,b]
            for r in range(k):
                e = 1<<r
                T[:,e:2*e] += T[:,b:b+e]
        for k in range(n):
            b = 1<<k
            T = B.reshape(d,-1,2*b)
            T[:,:,b] -= T[:,:,0]
            for r in range(k):
                e = 1<<r
                T[:,:,b:b+e] -= T[:,:,e:2*e]
        np.negative(B,out=B)
        B[rows,drop] += comb(K+1,j)
    assert not B.any()
    # Both sides have degree at most 2n. Integer evaluation avoids
    # modular collisions and makes this an identity test.
    co = co[::-1]
    for y in range(-n,n+1):
        s = 1-y
        exact = sum(int(y**j*s**(K-j))*C.astype(object) for j,C in enumerate(co))
        for p in range(d):
            for q in range(d):
                got = transfer(p,q,n,y,s)
                assert got==exact[p,q],(n,p,q,y,got,exact[p,q])
    print("width",n+1,"polynomial identities",d*d,
          "exact evaluations per identity",K+1,"elapsed",round(monotonic()-start,1),flush=True)

for n in (3,5,7,8):
    exact_sylvester(n)

# Independently verify the proposed positive terminal functional on arbitrary
# polynomial rows. G_i=(1-c) sum_{j>=0} c^j P(i+j) is a rational function.
import sympy as sp
from itertools import combinations
z = sp.Symbol("z")
c = sp.Rational(-2,3)
y = 1/(1-c)
s = 1-y

def lap(poly,i):
    v = [poly(i+j) for j in range(poly.degree()+1)]
    ans = 0
    for k in range(len(v)):
        ans += (-s)**k*v[0]
        v = [b-a for a,b in zip(v,v[1:])]
    return ans

for degrees in ((0,),(3,),(1,3),(0,2,4),(1,2,4,5)):
    polys = [sp.Poly(z**k,z) for k in degrees]
    m = len(polys)
    G = sp.Matrix([[lap(f,i) for i in range(m+1)] for f in polys])
    pred = (-s)**m*sum(G[:,list(idx)].det() for idx in combinations(range(m+1),m))
    # Sum det[p_i(x_j); c^x_j] over all (m+1)-subsets of [0,t+m-1].
    # As a function of t this has shape A(t)+c^t B(t).
    # Fit by killing the exponential-polynomial sector with (E-c)^(D+1);
    # invert the same difference operator on the remaining polynomial.
    D = m+1+sum(degrees)
    # Use a streaming exterior-product subset sum at each t, retaining
    # every minor rather than enumerating all subsets.
    def vals(num):
        masks = range(1<<(m+1))
        v = [0]*len(masks)
        v[0] = 1
        out = []
        for x in range(m+num):
            if x>=m:
                out.append(v[-1])
            col = [f(x) for f in polys]+[c**x]
            for mask in reversed(masks):
                if mask:
                    v[mask] += sum((-1)**((mask>>(i+1)).bit_count())*col[i]*v[mask^(1<<i)]
                                   for i in range(m+1) if mask>>i&1)
        return out
    seq = vals(2*D+4)
    for _ in range(D+1):
        seq = [b-c*a for a,b in zip(seq,seq[1:])]
    # (E-c)^(-D-1) = ((1-c)+Delta)^(-D-1) on degree-D polynomials.
    ans = 0
    for k in range(D+1):
        ans += (-1)**k*comb(D+k,k)*seq[0]/(1-c)**(D+1+k)
        seq = [b-a for a,b in zip(seq,seq[1:])]
    assert all(v==0 for v in seq)
    assert (1-c)*ans==pred,(degrees,ans,pred)
    print("terminal minors verified for polynomial row degrees",degrees,flush=True)
```
