```python
from itertools import product, permutations
from fractions import Fraction as F
from math import lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

tail = list(product((-1,1), repeat=2))
def canon(v):
    return tuple(v) if next(x for x in v if x)>0 else tuple(-x for x in v)
def orb(h):
    return {canon((h[0],y*h[1],*(h[2+tail.index((i*y,j*z))] for i,j in tail))) for y,z in tail}

R = set()
for typ in ("000011","001111","011112","111111","111113","111122","111223"):
    for v in set(permutations(map(int,typ))):
        ix = [i for i in range(6) if v[i]]
        for signs in product((-1,1), repeat=len(ix)-1):
            h = list(v)
            for i,z in zip(ix[1:],signs):
                h[i] *= z
            R.add(tuple(h))
assert len(R)==3254
R = sorted({min(orb(h)) for h in R})
S = sorted({min(orb((1,)+s)) for s in product((-1,1),repeat=5)})
A4 = np.array([[4*sum(abs(sum(x*y for x,y in zip(s,h))) for s in orb(t))//len(orb(t))
                for t in S] for h in R],dtype=int)
A = A4/4

def feat(h):
    return h[0],h[1],sum(h[2:]),sum(i*x for x,(i,j) in zip(h[2:],tail)),sum(j*x for x,(i,j) in zip(h[2:],tail))
f = [feat(h) for h in R]
b2 = [(20*i+16*p)**2+(15*j+9*q)**2 for i,j,p,q,t in f]
b = np.sqrt(b2)/25
q0 = F(16,25)
special = {}
for i,(h,(k,l,p,q,t)) in enumerate(zip(R,f)):
    if abs(k)==abs(l)==1 and not any(h[2:]):
        special[i] = (1,0)
    elif not k and not l and sum(bool(x) for x in h)==2 and sum(bool(x) for x in h[2:4])==1 and sum(bool(x) for x in h[4:])==1:
        special[i] = (0,2) if p else (2,-2)
    elif not k and not l and (abs(p)==4 or abs(q)==4):
        # Only the two saturated +/-1 quartets, not any other ray type.
        if all(abs(x)==1 for x in h[2:]):
            special[i] = (0,4) if p else (4,-4)
assert len(special)==7
other = [i for i in range(len(R)) if i not in special]

def endpoint(Q):
    E = [[1]*len(S)]+[[F(int(x),4) for x in A4[i]] for i in special]
    rhs = [F(1)]+[k+l*Q for k,l in special.values()]
    r=linprog([0]*len(S)+[-1],A_ub=np.c_[-A[other],np.ones(len(other))],b_ub=-b[other],
              A_eq=np.c_[np.array(E,float),np.zeros(len(E))],b_eq=np.array(rhs,float),
              bounds=[(0,None)]*len(S)+[(None,None)],method="highs-ds")
    if not r.success:
        return None
    # Keep zero probabilities zero, then round within the exact affine face.
    for j in np.flatnonzero(r.x[:-1]<1e-10):
        E.append([int(i==j) for i in range(len(S))])
        rhs.append(F(0))
    mat=sp.Matrix(E)
    rows=list(mat.T.rref()[1]); piv=list(mat.rref()[1])
    free=[j for j in range(len(S)) if j not in piv]
    inv=mat.extract(rows,piv).inv()
    for den in [50,100,200,500,1000,10000,1000000]:
        pp=[F(round(x*den),den) for x in r.x[:-1]]
        for j,v in zip(piv,inv*sp.Matrix([rhs[i]-sum(E[i][k]*pp[k] for k in free) for i in rows])):
            pp[j]=F(v)
        if min(pp)<0 or any(sum(x*y for x,y in zip(row,pp))!=z for row,z in zip(E,rhs)):
            continue
        D=lcm(*(x.denominator for x in pp)); mass=[int(x*D) for x in pp]
        dist=[F(sum(int(x)*y for x,y in zip(row,mass)),4*D) for row in A4]
        assert all(dist[i]==k+l*Q for i,(k,l) in special.items())
        # For coefficient changes <= delta in (d1,d2,a*d1,b*d2,c*d3),
        # triangle inequality bounds the norm change by delta*K_h.
        K=[abs(k)+abs(l)+abs(p)+abs(q)+abs(t) for k,l,p,q,t in f]
        for n in (16,24,32,48,64,96,128,192,256,512,1024,2048):
            delta=F(1,n)
            if all(dist[i]>=delta*K[i] and (dist[i]-delta*K[i])**2>=F(b2[i],625) for i in other):
                return D,mass,delta
    return None

for step in [F(1,20),F(1,32),F(1,50),F(1,100)]:
    bounds = [endpoint(q0+eps*step) for eps in (-1,1)]
    print("q endpoints",q0-step,q0+step,"certificates (denominator, orbit masses, allowed uniform coefficient change):",bounds,flush=True)
print("sign orbit order:",S)
```

