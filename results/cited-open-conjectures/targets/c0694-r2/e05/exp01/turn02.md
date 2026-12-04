```python
from pathlib import Path
src = r'''
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial, prod
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

@lru_cache(None)
def parts(n, cap=16):
    if n==0: return ((),)
    return tuple((a,)+b for a in range(min(n,cap),0,-1) for b in parts(n-a,a))

def z(lam):
    return prod(a**k*factorial(k) for a,k in Counter(lam).items())

@lru_cache(None)
def chi(lam,mu):
    if not mu: return int(not lam)
    beta = tuple((lam[i] if i<len(lam) else 0)+15-i for i in range(16))
    total=0
    for b in beta:
        a=b-mu[0]
        if a<0 or a in beta: continue
        new=sorted((set(beta)-{b})|{a},reverse=True)
        nu=tuple(v for i,x in enumerate(new) if (v:=x-15+i)>0)
        total+=(-1)**sum(a<x<b for x in beta)*chi(nu,mu[1:])
    return total

P=parts(16)
ev=[i for i,p in enumerate(P) if not len(p)%2]
zero=[i for i,p in enumerate(P) if sum(a*(a-1)//2-i*a for i,a in enumerate(p))==0]
idt=P.index((1,)*16)
def bt(*p): return P.index(tuple(p)+(1,)*(16-sum(p)))
def typ(g):
    S=set(range(len(g)))
    ls=[]
    while S:
        j=next(iter(S)); k=0
        while j in S:
            S.remove(j); k+=1; j=g[j]
        ls.append(k)
    return tuple(sorted(ls,reverse=True))
def mul(g,h): return tuple(h[i] for i in g)
def perm(*cycs,n=16):
    g=list(range(n))
    for cyc in cycs:
        for i,j in zip(cyc,cyc[1:]+cyc[:1]): g[i]=j
    return tuple(g)
I=tuple(range(16))
T=[perm((i,j)) for i,j in combinations(I,2)]
forb={mul(t,u) for i,t in enumerate(T) for u in T[:i]}
'''
Path("pin16lib.py").write_text(src)
exec(src)
from sympy import Matrix
C=np.array([[chi(lam,mu) for mu in P] for lam in P],dtype=np.int64)
Z=C[zero,:]
basis=list(Matrix(Z[:,ev].tolist()).T.rref()[1])
Z=Z[basis,:]
print("zero shapes", [P[zero[i]] for i in basis],flush=True)

# For even g use the trial density 120 f(g) = 1 + v.(Z(g)+Z(g c^-1)).
# Every trial density satisfies ALL odd-orbit equations; bounds remain to be tested.
# Class algebra: a type pair (i,j) occurs iff sum_l chi_l(i)chi_l(j)chi_l(c)/degree_l > 0.
from math import lcm
L=lcm(*(int(d) for d in C[:,idt]))
E=C[:,ev].astype(object)
for c in [bt(5),bt(4,2)]:
    w=np.array([int(a)*(L//int(d)) for a,d in zip(C[:,c],C[:,idt])],dtype=object)
    active=(E.T@(E*w[:,None]))>0
    pairs=[(i,j) for a,i in enumerate(ev) for b,j in enumerate(ev[:a+1]) if active[a,b]]
    A=np.array([Z[:,i]+Z[:,j] for i,j in pairs])
    B=Z[:,idt]+Z[:,c]
    # Scale the variables by degree to condition the optimizer.
    ds=Z[:,idt].astype(float)
    res=linprog(-B/ds,A_ub=np.vstack([-A,A])/ds,b_ub=np.r_[np.ones(len(A)),119*np.ones(len(A))],
                bounds=(None,None),method="highs")
    print("branch",P[c],"realized type pairs",len(pairs), "two-radial trial status",res.message,flush=True)
    if res.success:
        slack=np.r_[A@ (res.x/ds)+1,119-A@(res.x/ds)]
        tight=np.where(abs(slack)<1.e-7)[0]
        def ix(k): return k%len(A)
        rows=[A[ix(k)].tolist() for k in tight]
        piv=list(Matrix(rows).T.rref()[1])
        if len(piv)==len(ds):
            x=Matrix([rows[q] for q in piv]).inv()*Matrix([119 if tight[q]>=len(A) else -1 for q in piv])
            from sympy import Rational
            den=lcm(*(int(y.q) for y in x))
            xn=np.array([int(y*den) for y in x],dtype=object)
            vals=A.astype(object)@xn+den
            print("exact trial pin density",Rational(den+B.astype(object)@xn,120*den),
                  "bound violations",sum(v<0 or v>120*den for v in vals),
                  "tight type pairs",len(tight),flush=True)
        else:
            print("approximate trial pin density",(1-res.fun)/120,"tight rank",len(piv))
```
