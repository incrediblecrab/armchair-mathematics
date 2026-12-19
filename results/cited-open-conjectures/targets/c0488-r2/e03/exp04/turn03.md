```python
from itertools import product, combinations_with_replacement
from math import gcd
import numpy as np
import sympy as sp

A = (0,1,2,3,4)
cases = [(0,1,46,47,63), (0,3,46,49,65), (0,4,46,51,65),
         (0,5,46,48,65), (0,9,18,32,41), (0,9,28,46,65),
         (0,14,25,30,76), (0,16,35,46,65), (0,17,33,46,65)]
D = [(0,)+s for s in product(range(3),repeat=4)]
M = [tuple(s.count(i) for i in range(5))
     for s in combinations_with_replacement(range(5),3)]
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

# 0,1,w,1+w encoded by 0,1,2,3, with w^2=w+1.
mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
wp = (1,2,3)
def kernel(X):
    polys = []
    for t in range(7):
        U = [u for u in M if dot(A,u)%7==t]
        R = [[wp[dot(D[x],u)%3] for u in U] for x in X]
        piv = []
        for j in range(len(U)):
            k = len(piv)
            l = next((l for l in range(k,len(R)) if R[l][j]),None)
            if l is None:
                continue
            R[k],R[l] = R[l],R[k]
            R[k] = [mul[(0,1,3,2)[R[k][j]]][a] for a in R[k]]
            for l in range(len(R)):
                if l!=k and R[l][j]:
                    R[l] = [a^mul[R[l][j]][b] for a,b in zip(R[l],R[k])]
            piv.append(j)
        for j in sorted(set(range(len(U)))-set(piv)):
            p = [(U[j],1)] + [(U[v],R[i][j]) for i,v in enumerate(piv) if R[i][j]]
            assert all(not xor_terms(p,D[x]) for x in X)
            polys.append(p)
    return polys

def xor_terms(p,c):
    a = 0
    for u,b in p:
        a ^= mul[b][wp[dot(u,c)%3]]
    return a

def bezout(X):
    for k,j in product(range(1,7),range(7)):
        b = tuple((k*i+j)%7 for i in A)
        b = tuple(i-min(b) for i in b)
        for x in X:
            C = {tuple((c+s*(v-b[0]))%3 for c,v in zip(D[x],b)) for s in range(3)}
            hits = tuple(y for y in X if D[y] in C)
            if 7*len(hits) > 3*max(b):
                return x,b,hits

# A second exact curve test: substitute x_i = w^(c_i) t^(b_i)
# in each kernel cubic and check every coefficient of t separately.
bs = np.array(sorted((b for b in product(range(7),repeat=5)
                      if min(b)==0 and gcd(*b)==1 and b<tuple(max(b)-v for v in b)),
                     key=lambda b:(max(b),b)),dtype=np.int16)
def monomial_curve(P,X):
    for x in X:
        B = bs
        for p in P:
            if not len(B):
                break
            U = np.array([u for u,a in p],dtype=np.int16)
            ex = B@U.T
            cf = np.array([mul[a][wp[dot(u,D[x])%3]] for u,a in p],dtype=np.uint8)
            ok = np.ones(len(B),dtype=bool)
            for j in range(len(cf)):
                ok &= np.bitwise_xor.reduce((ex==ex[:,j,None])*cf,axis=1)==0
            B = B[ok]
        if len(B):
            return x,tuple(map(int,B[0]))

def chart_dimension(P,chart):
    w = sp.Symbol('w')
    xs = sp.symbols('x0:5')
    vs = tuple(x for i,x in enumerate(xs) if i!=chart)+(w,)
    xs = [x if i!=chart else 1 for i,x in enumerate(xs)]
    pol = [w*w+w+1]
    for p in P:
        pol.append(sum((0,1,w,w+1)[a]*sp.prod(x**n for x,n in zip(xs,u)) for u,a in p))
    G = sp.groebner(pol,*vs,order='grevlex',modulus=2)
    L = [f.LM(order=G.order).exponents for f in G.polys]
    if (0,)*len(vs) in L:
        return -1,[],len(L)
    # A variable with no pure power in the leading ideal gives infinitely
    # many linearly independent standard monomials over F2.
    free = [str(x) for i,x in enumerate(vs) if not any(
            e[i]>0 and sum(e)==e[i] for e in L)]
    return int(bool(free)),free,len(L)

for X in cases:
    P = kernel(X)
    cut = bezout(X)
    if cut is not None:
        print(X,"kernel",len(P),"curve (anchor, exponents, incident centers):",cut,flush=True)
        continue
    cut = monomial_curve(P,X)
    if cut is not None:
        print(X,"kernel",len(P),"verified kernel curve (anchor, exponents):",cut,flush=True)
        continue
    for j in range(5):
        flag,free,n = chart_dimension(P,j)
        print(X,"kernel",len(P),"chart",j,"positive-dimensional" if flag==1 else
              ("empty" if flag==-1 else "finite"),"free powers",free,"GB size",n,flush=True)
        if flag==1:
            break
```
