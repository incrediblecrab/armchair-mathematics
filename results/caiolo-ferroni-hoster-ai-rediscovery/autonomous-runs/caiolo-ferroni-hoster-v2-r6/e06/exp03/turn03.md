```python
from itertools import product
from functools import cache
from math import comb, gcd, prod
import numpy as np
import sympy as sp

# Direct incidence-kernel inversion, independent of the augmented recursion.
# Z[F,W] counts W's of the given type below a fixed F. On bottom rows,
# right convolution by (chi^rev)^sgn acts as Z_{-1} (Z^{-1})_{-x},
# where subscript t multiplies each entry by t^(rank gap).
nodes = (-4,-3,-2,-1,0,2,3,4,5)
evalmat = sp.Matrix([[x**j*(1+x)**(8-2*j) for j in range(5)] for x in nodes])
recover = evalmat[:5,:].inv()

def direct(r,Z):
    Z = np.array(Z,dtype=object)
    n = len(r)
    inv = np.eye(n,dtype=object)
    for i in range(1,n):
        inv[i,:i] = -(Z[i,:i] @ inv[:i,:i])
    d = np.maximum(0,np.subtract.outer(r,r))
    def twist(A,t):
        return A*np.array([t**i for i in range(10)],dtype=object)[d]
    S = twist(Z,-1)
    vals = []
    for x in nodes:
        U = twist(inv,-x)
        h,v = [1]*n,[1]*n
        for i in range(1,n):
            u = U[i,:i] @ h[:i]
            num = u + S[i,:i] @ v[:i]
            h[i],rem = divmod(num,x-1)
            assert rem == 0
            v[i] = h[i]+u
        vals.append(h[-1])
    g = recover*sp.Matrix(vals[:5])
    assert evalmat*g == sp.Matrix(vals) and all(t.is_Integer for t in g)
    return tuple(map(int,g))

def actual(kind,b,c):
    size = (4,2,5,2) if kind=="single" else (4,5,4,5)
    def local(i,j,p,on):
        if kind=="single":
            return min(5,i+j+p,4+j) if on else min(5,i+j+p)
        return min(5,i+j+p)-int((i+p,j)==(0,5) or (on and (i+p,j)==(5,0)))
    def rank(x):
        i,j,k,l = x
        s,t = local(i,j,0,b),local(k,l,0,c)
        return s+t-int(s==local(i,j,1,b) and t==local(k,l,1,c))
    flat = []
    for x in product(*(range(v+1) for v in size)):
        q = rank(x)
        if all(rank(x[:j]+(v+1,)+x[j+1:])>q for j,v in enumerate(x) if v<size[j]):
            flat.append((q,x))
    flat.sort()
    Z = [[prod(comb(f,w) for f,w in zip(F,W)) for _,W in flat] for _,F in flat]
    return direct([q for q,_ in flat],Z)

for kind in ("single","graph22"):
    print("direct actual",kind,[actual(kind,b,c) for b,c in ((0,0),(1,0),(0,1),(1,1))],flush=True)

# Recompute the unbounded-cell sign certificate with the same direct inverse.
basis = [(bad,H,t) for bad in (0,1) for H in (("-", "N","P") if bad else ("-","N"))
         for t in range(4)]
def formal(bad,H,t):
    states = []
    for k in range(t+1):
        states.append((k,False,k<3 or not bad,{i:comb(k,i) for i in range(k+1)}))
    sub = states[-1][3].copy()
    if H!="-":
        sub[len(states)] = 1
        states.append((4,H=="P",H=="P",sub.copy()))
    sub[len(states)] = 1
    states.append((5,True,True,sub))
    return states

def pair(L,R):
    flat = sorted((s+t-int(a and b),i,j) for i,(s,a,c,_) in enumerate(L)
                   for j,(t,b,e,_) in enumerate(R) if (not a or e) and (not b or c))
    Z = [[L[i][3].get(u,0)*R[j][3].get(v,0) for _,u,v in flat] for _,i,j in flat]
    return direct([q for q,_,_ in flat],Z)

K = len(basis)
M = np.zeros((5,K,K),dtype=object)
for i,L in enumerate(basis):
    for j in range(i+1):
        M[:,i,j] = M[:,j,i] = pair(formal(*L),formal(*basis[j]))

@cache
def scaled(mode,i,j,k):
    a,b = (4+i if mode else 3),4+j
    N = a+b-3+k+int(not mode)
    den = 4*comb(a,3)*comb(b,4)
    V = []
    for bad,H,t in basis:
        v = 0
        if bad==mode:
            for l in range(t,4):
                P = mode*4*comb(b,4)*comb(N,3)*comb(a,l)
                Q = comb(a,3)*comb(N,3)*(N-a)*comb(b,l)
                z = {"P":P,"N":Q,"-":den*comb(N,l)-P-Q}[H]
                v += (-1)**(l-t)*comb(l,t)*z
        V.append(v)
    return np.array(V,dtype=object)

def diff(n):
    return [(-1)**(n-i)*comb(n,i) for i in range(n+1)]

rays,base = set(),[]
nz = 0
for mode in (0,1):
    for i in range(11 if mode else 1):
        for j in range(11-i):
            for k in range(11-i-j):
                row = sum(s*t*v*scaled(mode,l,m,n)
                          for l,s in enumerate(diff(i)) for m,t in enumerate(diff(j))
                          for n,v in enumerate(diff(k)))
                h = gcd(*row)
                if h:
                    nz += 1
                    ray = tuple(a//h for a in row)
                    rays.add(ray)
                    if i+j+k==0:
                        base.append(ray)
X = np.array(sorted(rays),dtype=object)
B = np.array(base,dtype=object)
print("nonzero finite differences, primitive directions:",nz,len(rays),flush=True)
for label,p,q,s in [("0",0,1,1),("-1/32",-1,32,-1),("-1/4",-1,4,1),
                    ("-1",-1,1,-1),("LC",1,0,1)]:
    A = sum(s*p**k*q**(4-k)*M[k] for k in range(5))
    V,C = X@A@X.T,B@A@B.T
    print(label,"signed min/max; zero entries; primitive constant-pair values:",
          V.min(),V.max(),sum(z==0 for z in V.flat),C.tolist(),flush=True)
    assert V.min()>=0 and C.min()>0
```
