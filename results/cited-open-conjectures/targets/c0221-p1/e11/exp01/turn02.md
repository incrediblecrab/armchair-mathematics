```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/vandermonde_lift_p7zjv7g2")
sys.path.insert(0, str(work))
from lift import *

src = r'''
from lift import pencil, first_order, mv, axpy, primitive
from collections import deque
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

def detmod(rows, p):
    piv={}; prod=1; order=[]
    for row in rows:
        t={j:x%p for j,x in row.items() if x%p}
        while t:
            j=min(t); a=t[j]
            if j not in piv:
                inv=pow(a,-1,p)
                piv[j]={k:v*inv%p for k,v in t.items()}
                order.append(j); prod=prod*a%p
                break
            for k,v in piv[j].items():
                b=(t.get(k,0)-a*v)%p
                if b: t[k]=b
                else: t.pop(k,None)
        else:
            return 0
    return prod*(-1)**sum(j>k for i,j in enumerate(order) for k in order[i+1:])%p

def fulltest(n):
    B,L,A,C,h=pencil(n)
    pairs,free,bad=first_order(A,C,h)
    assert not bad
    R,P=map(list,zip(*pairs)); r=len(P); col={j:k for k,j in enumerate(P)}
    rows=[{col[j]:v for j,v in A[i].items() if j in col} for i in R]
    dm=DomainMatrix.from_dod({i:{j:ZZ(v) for j,v in row.items()} for i,row in enumerate(rows)}, (r,r), ZZ)
    K,g=dm.inv_den(method="rref")
    K,g=K.cancel_denom(g)
    g=int(g)
    K=[{int(j):int(v) for j,v in row.items()} for row in
       (lambda d:[d.get(i,{}) for i in range(r)])(K.to_dod())]
    print("pivot minor n, r, determinant mod 1009, inverse denominator, inverse nnz:",
          n,r,detmod(rows,1009),g,sum(map(len,K)),flush=True)
    def solve_neg(rhs):
        z=[0]*len(B)
        for j,t in zip(P,mv(K,[rhs[i] for i in R])): z[j]=-t
        return z

    todo=deque(); echelon={}; generations={}
    def insert(z,level):
        t=primitive({j:v for j,v in enumerate(z) if v})
        while t:
            j=min(t)
            if j not in echelon:
                echelon[j]=t
                out=[0]*len(B)
                for k,v in t.items(): out[k]=v
                todo.append((out,level))
                generations[level]=generations.get(level,0)+1
                break
            e=echelon[j]; t=axpy(t,e,e[j],t[j])

    for j in free:
        z=solve_neg([row.get(j,0) for row in A]); z[j]=g
        assert not any(mv(A,z))
        insert(z,0)
    # F(v) is -g W^{-1}(Cv)_R inserted on the pivot coordinates.
    # Closure under F, with A F(v)=-g C(v), suffices to lift both roots.
    while todo:
        v,level=todo.popleft(); cv=mv(C,v); f=solve_neg(cv)
        err=[a+g*c for a,c in zip(mv(A,f),cv)]
        if any(err):
            i=next(i for i,x in enumerate(err) if x)
            print("OBSTRUCTION n,level,row,label,residual:",n,level,i,L[i],err[i],flush=True)
            return
        insert(f,level+1)
    print("EXACT CLOSED n, free, Krylov increments including roots, dimension:",
          n,free,list(generations.values()),len(echelon),flush=True)
'''
(work/"whole.py").write_text(src)
from whole import fulltest
for n in range(6,11):
    fulltest(n)
```
