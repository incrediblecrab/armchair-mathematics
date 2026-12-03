```python
from math import comb
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def possible_layers(c,n):
    if n < max(j for j in range(5) if c[j]):
        return False
    return all(0 <= sum(c[j]*B(n-j,k-j) for j in range(5)) <= B(n,k)
               for k in range(n+1))

def fourier_budget(c):
    # h[j] = sum over level j of 8 times the sign-output Fourier coefficient.
    h = [8*(j==0) - (-1)**j*sum(B(i,j)*2**(4-i)*c[i] for i in range(j,5))
         for j in range(5)]
    # All individual scaled coefficients are integers; their squared sum is 64.
    if sum(map(abs,h[1:])) > 64-h[0]**2:
        return -1
    # Each relevant variable costs at least 8 units of scaled total influence.
    return (4*(64-h[0]**2)-sum((4-j)*abs(h[j]) for j in range(1,4)))//8

def flip(c):
    return tuple((-1)**j*sum(B(i,j)*c[i] for i in range(j,5)) for j in range(5))

x = sp.symbols("x")
X = sp.Poly(x,x)
def hit(c):
    Q = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
    D = Q.diff()
    if Q.degree() < 2:
        return False
    roots = sp.polys.polytools.intervals([Q-X,D-2,D+2],inf=0,sup=1)
    return any(0 in ids and 1 not in ids and 2 not in ids
               and not (a==b and a in (0,1))
               and abs(D.eval((a+b)/2))>2 for (a,b),ids in roots)

@lru_cache(None)
def system(n,k):
    m = n-k
    uv = [(u,j-u) for j in range(2,5) for u in range(j+1) if u<=k and j-u<=m]
    ij = list(product(range(k+1),range(m+1)))
    M = np.array([[B(i,u)*B(j,v) for u,v in uv] for i,j in ij],dtype=int)
    H = np.array([[B(k,u)*B(m,v)*int(u+v==d) for u,v in uv] for d in (2,3,4)],dtype=int)
    return uv,ij,np.vstack([M,-M]),H

def certificate(n,c):
    a,s,*h = c
    uv,ij,M,H = system(n,abs(s))
    z = np.array([a+(1-2*a)*i for i,j in ij])
    b = np.r_[1-z,z]
    # q[u,v] is the average Mobius coefficient of a given bitype.
    # Minimize a common violation, then verify the dual witness in integers.
    r = linprog([0]*len(uv)+[1],A_ub=np.c_[M,-np.ones(len(b))],b_ub=b,
                A_eq=np.c_[H,np.zeros(3)],b_eq=h,
                bounds=[(None,None)]*len(uv)+[(0,None)])
    if not r.success or r.fun < 1e-10:
        return None
    scale = 10**10
    y = [max(0,round(-float(t)*scale)) for t in r.ineqlin.marginals]
    w = [round(-float(t)*scale) for t in r.eqlin.marginals]
    nz = [(i,v) for i,v in enumerate(y) if v]
    rhs = sum(v*int(b[i]) for i,v in nz) + sum(t*j for t,j in zip(w,h))
    for l,(u,v) in enumerate(uv):
        residual = sum(t*int(M[i,l]) for i,t in nz)+sum(t*int(row[l]) for t,row in zip(w,H))
        rhs += 2**(u+v-1)*abs(residual)
    if rhs < 0:
        return rhs, [(ij[i%len(ij)],"+" if i<len(ij) else "-",t) for i,t in nz],w
    return None

counts = Counter()
survive = []
explicit = (0,7,-17,10,1)
for a,b,k,l in product(range(2),range(2),range(33),range(33)):
    s,t = (1-2*a)*k,(2*b-1)*l
    for v in range(17):
        d = v-8*(a+b)-2*(s-t)
        c = (a,s,3*(b-a)-2*s-t+d,-2*(b-a)+s+t-2*d,d)
        if not any(c[2:]):
            continue
        n = fourier_budget(c)
        if n < max(k,l) or not possible_layers(c,n):
            continue
        counts["budget+layers"] += 1
        if not hit(c):
            continue
        counts["slope hit"] += 1
        for direction,p in enumerate((c,flip(c))):
            cert = certificate(n,p)
            if cert is not None:
                counts["certified exclusions"] += 1
                if c==explicit:
                    print("explicit:",n,direction,cert,flush=True)
                break
        else:
            survive.append((n,c))
print(counts)
print("uncertified survivors:",survive)
```
