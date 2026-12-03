```python
from itertools import permutations
from collections import Counter
from math import factorial, prod
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
import sympy as sp

G = [tuple((-1 if m >> i & 1 else 1)*p[i] for i in range(4))
     for p in permutations(range(1,5)) for m in range(16)]
I = {g:i for i,g in enumerate(G)}
def mul(g,h): return tuple((1 if j>0 else -1)*g[abs(j)-1] for j in h)
M = np.array([[I[mul(g,h)] for h in G] for g in G], dtype=np.uint16)
conj = M[M,np.argmax(M==0,axis=1)[:,None]]
def typ(g):
    pos,neg,seen = [],[],set()
    for i in range(4):
        if i in seen: continue
        j,sg,n=i,1,0
        while j not in seen:
            seen.add(j)
            sg*=1 if g[j]>0 else -1
            j=abs(g[j])-1
            n+=1
        (pos if sg==1 else neg).append(n)
    return tuple(sorted(pos)),tuple(sorted(neg))
ts=list(dict.fromkeys(map(typ,G)))
cl=np.array([ts.index(typ(g)) for g in G])
size=np.bincount(cl)
def col(H):
    n=384*np.bincount(cl[list(H)],minlength=20)
    d=len(H)*size
    assert np.all(n%d==0)
    return tuple(map(int,n//d))
def sub(gens):
    H=[0]
    seen={0}
    for x in H:
        for i in gens:
            y=int(M[x,i])
            if y not in seen:
                seen.add(y); H.append(y)
    return sorted(H)
cycgens=[int(np.flatnonzero(cl==i)[0]) for i in range(20)]
cyccols=[col(sub([x])) for x in cycgens]
Ci=sp.Matrix(cyccols).T.inv()
reps={c:((g,) if g else ()) for g,c in zip(cycgens,cyccols)}
queue=[(np.array([0],dtype=np.uint16),())]
used={queue[0][0].tobytes()}
for H,gens in queue:
    reps.setdefault(col(H),gens)
    ins=np.zeros(384,dtype=bool); ins[H]=True
    visited=ins.copy()
    for x in np.flatnonzero(np.all(ins[conj[:,list(gens)]],axis=1)):
        if visited[x]: continue
        Hx=M[H,x]; visited[Hx]=True
        xx=M[x,x]
        if ins[xx]: K=np.sort(np.r_[H,Hx])
        elif ins[M[x,xx]]:
            K=np.sort(np.r_[H,Hx,M[H,xx]]); visited[M[H,xx]]=True
        else: continue
        if K.tobytes() in used: continue
        used.update(row.tobytes() for row in np.sort(conj[:,K],axis=1))
        queue.append((K,gens+(int(x),)))
assert len(reps)==191
A=np.array(list(reps),dtype=np.int64).T
gs=list(reps.values())
def vol(s,a):
    return [factorial(s*len(p))*(2*a)**(s*len(p))*2**(s*len(n))*prod(p)**s
            // (1+int(any(j%2 for j in p))) for p,n in ts]
def diffs(s,b,h):
    vs=[vol(s,b+h*j) for j in range(4*s+1)]
    while vs:
        yield vs[0]
        vs=[[y-x for x,y in zip(v,w)] for v,w in zip(vs,vs[1:])]
def test(v):
    x=Ci*sp.Matrix(v)
    if all(t>=0 and t.is_Integer for t in x):
        print("cyclic",[(i,int(t)) for i,t in enumerate(x) if t],flush=True)
        return True
    b=np.array(v)
    ok=np.flatnonzero(np.all(A<=b[:,None],axis=0))
    K=A[:,ok]
    ub=np.array([min(int(t)//int(c) for t,c in zip(v,A[:,i]) if c) for i in ok])
    # Charge noncyclic orbits to obtain a short correction to the cyclic inverse.
    costs=[(1+len(gs[i])/1000) if i>=20 else 1e-10 for i in ok]
    res=milp(costs,integrality=np.ones(len(ok)),bounds=Bounds(0,ub),
             constraints=LinearConstraint(K,b,b),options={"time_limit":14.0})
    if res.x is None:
        print("no verified solution, solver status",res.status,flush=True)
        return False
    z=[round(t) for t in res.x]
    assert min(z)>=0 and [sum(int(c)*m for c,m in zip(row,z)) for row in K]==v
    exc=[(gs[i],m) for i,m in zip(ok,z) if i>=20 and m]
    for g,m in exc: x-=m*Ci*sp.Matrix(col(sub(g)))
    assert all(t>=0 and t.is_Integer for t in x)
    print("noncyclic correction (generators,multiplicity)",exc,
          "residual cyclic",[(i,int(t)) for i,t in enumerate(x) if t],flush=True)
    return True
print("cyclic generators",cycgens,flush=True)
out=[]
for k,v in enumerate(diffs(1,1,1)):
    print("s=1 forward difference at 1, k=",k,flush=True)
    out.append(test(v))
if not all(out):
    # Odd a are covered by tensoring V(1,1) with the signed action on
    # (Z/a)^4, and similarly for twice an odd integer starting with V(1,2).
    # All multiples of four are covered by this Newton expansion.
    print("s=1 base a=2",flush=True); test(vol(1,2))
    for k,v in enumerate(diffs(1,4,4)):
        print("s=1 base=step=4 k=",k,flush=True); test(v)
print("s=2 base a=1",flush=True); test(vol(2,1))
for k,v in enumerate(diffs(2,1,1)):
    if k:
        x=Ci*sp.Matrix(v)
        assert all(t>=0 and t.is_Integer for t in x)
        print("s=2 difference",k,"cyclic support",sum(t!=0 for t in x),
              "dimension",v[0],flush=True)
```
