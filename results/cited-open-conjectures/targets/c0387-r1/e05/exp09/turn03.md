```python
from math import comb
from collections import defaultdict
from functools import cache
import numpy as np
from scipy.optimize import linprog
import sympy as sp

def triples(n):
    return ((i,j,n-i-j) for i in range(n+1) for j in range(n-i+1))

def direct(u,v):
    ans = 0
    for a,c,e in triples(u):
        for b,d,f in triples(v):
            x = a+c
            ans += (comb(x+1,3)+(b+d+2)*comb(x+1,2)+(x+1)*(b+1)*(d+1))*(e+f+1)*comb(a+b+d+2,2)
    return ans

C = {}
for n in range(7):
    for i in range(n+1):
        j = n-i
        v = direct(i,j)-sum(c*comb(i+2,p+2)*comb(j+2,q+2) for (p,q),c in C.items())
        if v:
            C[i,j] = v

# C uses the basis binom(u+2,r+2) binom(v+2,l+2). After removing
# (1-t)^(-3) in each variable its one-variable basis is z^r, z=t/(1-t).
def multiply_M(r):
    return [(r,comb(r+2,2)),(r+1,(r+2)*(r+3)),(r+2,comb(r+4,2))]

def step(C):
    E = defaultdict(int)
    for (r,l),w in C.items():
        for i,a in multiply_M(r):
            for j,b in multiply_M(l):
                E[i,j] += w*a*b
    return E

# In x=1+2z, x^(i-2p)(x^2-1)^p corresponds to
# 4^p t^p(1+t)^(i-2p)/(1-t)^(i+3).
# Seek a nonnegative decomposition into products of such blocks with
# i+j=s. Symmetrizing the two variables does not change the diagonal specialization.
for m in range(1,6):
    s = 4*m+2
    T = defaultdict(int)
    for (r,l),w in C.items():
        for a in range(r+1):
            for b in range(l+1):
                T[a,b] += w*2**(s-r-l)*comb(r,a)*comb(l,b)*(-1)**(r+l-a-b)
    assert all(v+T.get((b,a),0)==0 for (a,b),v in T.items() if (a+b)%2)
    rows = [(a,b) for a in range(s+1) for b in range(min(a,s-a)+1) if not (a+b)%2]
    cols = [(i,j,p,q) for i in range(s//2,s+1) for j in [s-i]
            for p in range(i//2+1) for q in range(j//2+1) if i!=j or p>=q]
    def coef(a,i,p):
        d,r = divmod(i-a,2)
        return (-1)**d*comb(p,d) if not r and 0<=d<=p else 0
    A = sp.Matrix([[coef(a,i,p)*coef(b,j,q)+coef(b,i,p)*coef(a,j,q)
                    for i,j,p,q in cols] for a,b in rows])
    B = sp.Matrix([T[a,b]+T[b,a] for a,b in rows])
    scaled_B = np.array(B,dtype=float).ravel()
    scale = max(abs(scaled_B))
    lp = linprog(np.ones(len(cols)), A_eq=np.array(A,dtype=float),
                 b_eq=scaled_B/scale, bounds=(0,None),method="highs-ds")
    print("gate/cycle m",m,"nonnegative separated-gamma LP:",lp.message,flush=True)
    if lp.success:
        support = [i for i,c in enumerate(lp.x) if c>1e-10]
        S = A[:,support]
        sol = sp.linsolve((S,B))
        if sol is not sp.EmptySet and len(sol)==1:
            w = sp.Matrix(next(iter(sol)))
            if not w.free_symbols and min(w)>=0 and S*w==B:
                print("EXACT identity for 2^s*(T_unsym(x,y)+T_unsym(y,x));",
                      "each (i,j,p,q) denotes a block plus its swap:",
                      [(cols[h],c) for h,c in zip(support,w) if c],flush=True)
                # Repeated multiplication of a count by M(u)=binom(u+2,2)
                # sends the unscaled (i,p) block to blocks (i+2,p+l).
                def lift(i,p):
                    b = i-2*p
                    return [comb(p+2,2),(p+2)*(2*b+1),2*b*(b-1)]
                for i in range(s+1):
                    for p in range(i//2+1):
                        def block(i,p,k):
                            return sum(comb(i-2*p,h)*comb(k-p-h+i+2,i+2)
                                       for h in range(min(i-2*p,k-p)+1))
                        for k in range(i+5):
                            assert comb(k+2,2)*block(i,p,k) == sum(
                                c*block(i+2,p+l,k) for l,c in enumerate(lift(i,p)) if c)
                print("Verified block lift; this certificate propagates to all larger m.")
                break
    C = step(C)
```
