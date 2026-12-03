```python
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
import sympy as sp

# I is a triangle. Its clean tail 0 reaches j via p. A second circulation
# on the exterior tournament compensates the deletion column at j.
def build(m, eoff):
    p,j,q = 3,4,5
    E = list(range(6,6+m))
    z,e = E[0],E[eoff]
    n = 6+m
    H = [set() for _ in range(n)]
    H[0] = {1,p}
    H[1] = {2}
    H[2] = {0}
    H[p] = {j}
    H[j] = {z}
    H[q] = {0,1}
    for a,v in enumerate(E):
        H[v] = {E[(a+b)%m] for b in range(1,1+m//2)}
        if v != z: H[v].add(j)
    H[e].add(q)
    G = [s.copy() for s in H]+[{j}]
    for i in range(3): G[i].add(n)
    return H,G

def signed(H):
    n=len(H)
    S=[set().union(*(H[k] for k in row))-row-{i} for i,row in enumerate(H)]
    return S,np.array([[int(k in row)-int(k in S[i]) for k in range(n)]
                       for i,row in enumerate(H)],dtype=int)

def strongly_connected(H):
    for a in range(len(H)):
        seen={a}
        while True:
            new=seen.union(*(H[b] for b in seen))
            if seen==new: break
            seen=new
        if len(seen)!=len(H): return False
    return True

def diagnose(H,G):
    n=len(H)
    SH,MH=signed(H)
    SG,MG=signed(G)
    assert strongly_connected(H) and strongly_connected(G)
    assert all(v!=u and u not in G[v] for u,row in enumerate(G) for v in row)
    I={i for i in range(n) if n in G[i]}
    K=[SG[i]-{n}-SH[i] for i in range(n)]
    by=[(i,k) for i in I if not K[i] for k in H[i]&I]
    joint={a for a in range(n) if a not in I and H[a]&I=={0,1}}
    assert by==[(0,1)] and K[1]==K[2]=={4} and H[0]&I=={1} and joint=={5}
    return MH,MG

# LP is only a discovery tool. Accept a solution only after independently
# checking all margins, dual columns, support, and strict surplus over Q.
def full_support(H,M,N):
    n=len(H)
    arcs=[(a,b) for a,row in enumerate(H) for b in sorted(row)]
    t=len(arcs)
    out=np.zeros((n,t),dtype=int)
    inc=out.copy()
    for k,(a,b) in enumerate(arcs):
        out[a,k]=inc[b,k]=1
    gap=N.sum(axis=1)[:n]
    for enforce_arcs in [True,False]:
        lower=np.eye(t,dtype=int) if enforce_arcs else out
        A=np.vstack([np.column_stack([M.T@out,np.zeros(n)]),
                     np.column_stack([-lower,np.ones(len(lower))]),
                     np.r_[-gap@out,1]])
        eq=np.vstack([np.column_stack([out-inc,np.zeros(n)]),np.r_[np.ones(t),0]])
        sol=linprog(np.r_[np.zeros(t),-1],A_ub=A,b_ub=np.zeros(len(A)),
                    A_eq=eq,b_eq=np.r_[np.zeros(n),1],bounds=(0,None),method="highs")
        if not sol.success or sol.x[-1]<1e-8: continue
        f=[Q(float(x)).limit_denominator(10**7) for x in sol.x[:t]]
        y=[sum(f[k] for k,(a,b) in enumerate(arcs) if a==i) for i in range(n)]
        assert all(x>=0 for x in f) and min(y)>0
        assert all(sum(f[k] for k,(a,b) in enumerate(arcs) if b==i)==y[i] for i in range(n))
        col=[sum(y[i]*int(M[i,k]) for i in range(n)) for k in range(n)]
        surplus=sum(y[i]*int(gap[i]) for i in range(n))
        assert max(col)<=0 and surplus>0 and (not enforce_arcs or min(f)>0)
        return enforce_arcs,y,surplus,[(a,b,str(x)) for (a,b),x in zip(arcs,f) if x]
    return None

found=False
for m in [3,5,7,9,11,13]:
    for eoff in range(m):
        H,G=build(m,eoff)
        M,N=diagnose(H,G)
        y=[m-2]*3+[0]*3+[1]*m
        col=np.array(y)@M
        surplus=int(np.array(y)@N.sum(axis=1)[:-1])
        assert col.max()<=0 and surplus==(m-5)//2
        ans=full_support(H,M,N)
        if eoff==0:
            print("m",m,"base columns",col.tolist(),"base surplus",surplus,
                  "det(M_original)",sp.Matrix(N).det(),flush=True)
        if ans:
            strict,y,s,f=ans
            print("exact positive margins:",m,eoff,"all arcs positive",strict,"y",list(map(str,y)),
                  "surplus",str(s),"flow",f,"det(M_original)",sp.Matrix(N).det(),flush=True)
            found=True
            break
    if found: break
```
