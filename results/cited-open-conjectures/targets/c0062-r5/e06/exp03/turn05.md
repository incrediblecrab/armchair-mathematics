```python
from itertools import product, combinations_with_replacement
from fractions import Fraction
from collections import Counter
import sympy as S
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

z,u,Y = S.symbols("z u Y")
G = S.Poly(-(
    Y**2*u**6*z**3*(z+1)**2 - Y**2*(u**5+u**4)*z*(z+1)
    - Y*u**6*(z**4+z**3) + Y*u**5*(-z**4-z**3+z**2)
    + Y*u**4*(-2*z**3+z**2+2*z)
    + Y*u**3*(-2*z**3-z**2+2*z)
    + Y*u**2*(-z**2+z+1) + Y*u*(z+1)
    + u**3*(z**3+2*z**2) + u**2*(z**2-z-1)
    + u*(z**2-2) - 1),z,u,Y)
dims=tuple(map(int,G.degree_list()))
def grid(d):
    return product(*(range(v+1) for v in d))
mons=list(grid(dims))
idx={p:i for i,p in enumerate(mons)}
rhs=[int(G.coeff_monomial(p)) for p in mons]
best=None

def verify(terms,tag):
    global best
    v=Counter()
    for (p,ds),c in terms:
        if c<=0: return False
        for bits in product(range(2),repeat=3):
            m=tuple(p[i]+sum(b*d[i] for b,d in zip(bits,ds)) for i in range(3))
            v[m]+=(-1)**sum(bits)*c
    if any(v[p]!=a for p,a in zip(mons,rhs)): return False
    score=(len(terms),max(c.denominator for _,c in terms))
    print(tag,"EXACT certificate; terms, largest denominator:",score,flush=True)
    if best is None or score<best[0]:
        best=(score,terms)
    return True

def search(limits,axis=False):
    ds=[d for d in grid(limits) if any(d) and
        (not axis or sum(d)==1)]
    cols=[]; key=[]; rows=[]; nums=[]; ptr=[0]
    for dirs in combinations_with_replacement(ds,3):
        rem=tuple(n-sum(d[i] for d in dirs) for i,n in enumerate(dims))
        if min(rem)<0: continue
        stencil=Counter()
        for bits in product(range(2),repeat=3):
            delta=tuple(sum(b*d[i] for b,d in zip(bits,dirs)) for i in range(3))
            stencil[delta]+=(-1)**sum(bits)
        for p in grid(rem):
            col={idx[tuple(a+b for a,b in zip(p,m))]:c
                 for m,c in stencil.items() if c}
            rows.extend(col); nums.extend(col.values()); ptr.append(len(rows))
            cols.append(col); key.append((p,dirs))
    A=csc_matrix((np.array(nums,dtype=float),rows,ptr),shape=(len(rhs),len(cols)))
    A.sort_indices()
    res=linprog(np.ones(len(cols)),A_eq=A,b_eq=rhs,bounds=(0,None),
                method="highs-ds",options={"time_limit":22})
    print("directions",limits,"axis",axis,"columns",len(cols),
          "LP",res.message,flush=True)
    if not res.success: return
    support=np.flatnonzero(res.x>1e-9)
    # A basic feasible support is independent. Solve its original integer
    # equations, rather than approximating the coordinates separately.
    B=S.zeros(len(rhs),len(support))
    for j,i in enumerate(support):
        for r,a in cols[i].items(): B[r,j]=a
    try:
        sol,par=B.gauss_jordan_solve(S.Matrix(rhs))
        if not par.rows:
            verify([(key[i],Fraction(int(c.p),int(c.q))) for i,c in zip(support,sol)
                    if c],"LP")
    except ValueError:
        print("rounded support inconsistent; not used as a certificate",flush=True)
    if all(abs(res.x[i]-round(res.x[i]))<1e-8 for i in support): return
    # Try integral decompositions on and near the optimal face. Success is
    # accepted only after multiplying all the three-factor products over Z.
    for tol in (1e-7,0.51):
        keep=np.flatnonzero(res.lower.marginals<tol)
        if len(keep)>12000: continue
        h=milp(np.ones(len(keep)),integrality=np.ones(len(keep)),
               bounds=Bounds(0,np.inf),
               constraints=LinearConstraint(A[:,keep],rhs,rhs),
               options={"time_limit":6})
        if h.x is not None:
            terms=[(key[i],Fraction(round(float(v)))) for i,v in zip(keep,h.x)
                   if round(float(v))]
            if verify(terms,"MILP"): break

for lim,axis in [((1,1,1),True),((1,1,1),False),
                 ((2,2,1),False),((5,6,2),False)]:
    search(lim,axis)
assert best is not None
print("BEST: exponents in order (z,u,Y), each term c*x^p*prod(1-x^d)")
for (p,ds),c in best[1]:
    print(str(c),p,ds)
```
