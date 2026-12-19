```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from functools import reduce
import networkx as nx
import numpy as np
import sympy as sp

# Seek a short, directly checkable certificate on the fiber where EVERY
# maximal Jacobian minor vanished. A single fixed Gram matrix gives only
# a quadratic in x, despite the degree-40 sign-factor contact polynomial.
G = nx.from_graph6_bytes(b"I@UmfZr~_")
A = nx.to_numpy_array(G, nodelist=range(10), dtype=np.int64)
assert max(map(len,nx.find_cliques(G))) == 3
w = np.array([184,8,8,184,184,184,184,13,13,0], dtype=np.int64)
assert sum(w) == 962
refs = sorted(set(range(20,1201,10)) | {1,5,552,1600,2400,4800})
denoms = [1,2,3,4,5,6,8,10,12,16,24,32,48,64,96,128]

def entries(Z,D):
    # C=ZZ'/D^2; integer K=D^4*(A+C)^{o2}. Convert to Python integers
    # before doing the polarized sums; no overflow-dependent decisions.
    Z = Z.astype(object)
    K = (D*D*A.astype(object) + Z@Z.T)**2
    b = w.astype(object)
    return int(K[9,9]),int(2*K[9]@b),int(b@K@b)

bank = []
for r in refs:
    b = w.copy()
    b[9] = r
    s = np.sqrt(b)
    l,V = np.linalg.eigh(s[:,None]*A*s)
    B = V[:,l<0]*np.sqrt(-l[l<0])/s[:,None]
    for D in denoms:
        Z = np.rint(D*B).astype(np.int64)
        bank.append((D,r,Z,entries(Z,D)))
bank.sort(key=lambda t:(t[0],abs(t[1]-552),t[1]))

def gap(row,target):
    D,r,Z,(a,b,c) = row
    h,k = target.as_integer_ratio()
    return (h*D**4-k*a, 2*962*h*D**4-k*b, 962**2*h*D**4-k*c)

def positive(g,lo,hi):
    a,b,c = g
    f = lambda x:(a*x+b)*x+c
    if f(lo)<=0 or (hi is not None and f(hi)<=0):
        return False
    if hi is None and (a<0 or (a==0 and b<0)):
        return False
    if a>0 and -b>2*a*lo and (hi is None or -b<2*a*hi):
        return 4*a*c>b*b
    return True

for target in [F(3,7),F(2,5),F(399,1000),F(199,500)]:
    gaps = [gap(row,target) for row in bank]
    i = next((i for i,g in enumerate(gaps) if positive(g,0,None)),None)
    pieces = None
    if i is not None:
        pieces = [(0,None,i)]
    else:
        for mid in sorted(range(50,1501,10),key=lambda m:abs(m-552)):
            i=next((i for i,g in enumerate(gaps) if positive(g,0,mid)),None)
            j=next((i for i,g in enumerate(gaps) if positive(g,mid,None)),None)
            if i is not None and j is not None:
                pieces=[(0,mid,i),(mid,None,j)]
                break
    if pieces is None:
        print("no one/two-piece certificate in bank",target,flush=True)
        continue
    for lo,hi,i in pieces:
        D,r,Z,_=bank[i]
        # Independent check of the integer gap polynomial from the explicit
        # adjacency and witness entries, not from the fitting procedure.
        x=sp.Symbol("x")
        v=sp.Matrix([*map(int,w[:9]),x])
        T=D**2*sp.Matrix(A.tolist())+sp.Matrix(Z.tolist())*sp.Matrix(Z.tolist()).T
        num,den=target.as_integer_ratio()
        P=sp.Poly(num*D**4*(x+962)**2-den*(v.T*T.applyfunc(lambda z:z*z)*v)[0],x)
        assert tuple(int(P.nth(j)) for j in (2,1,0))==gaps[i]
        assert positive(gaps[i],lo,hi)
        div=reduce(gcd,gaps[i])
        print("bound",target,"interval",(lo,hi),"D",D,"reference",r,
              "Z rows",Z.tolist(),"gap content",div,"primitive gap descending",
              [j//div for j in gaps[i]],flush=True)
```
