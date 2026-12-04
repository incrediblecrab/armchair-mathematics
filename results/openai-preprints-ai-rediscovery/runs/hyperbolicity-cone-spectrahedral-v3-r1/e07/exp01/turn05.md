```python
import itertools as it
import math
import numpy as np
import sympy as S

k = 4
E = [tuple(int(i == j) for j in range(3)) for i in range(3)]
def mons(d): return [(i,j,d-i-j) for i in range(d+1) for j in range(d+1-i)]
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def rot(p): return (p[0]+1)%3, (p[1][2],p[1][0],p[1][1])
def key(i,j,a,b): return tuple(sorted((i,j))),tuple(sorted((a,b)))

blocks = {}
for i,a in it.product(range(3),mons(k)):
    if a[i]+a[(i+1)%3]:
        blocks.setdefault(tuple(v%2 for v in add(E[i],a)),[]).append((i,a))
variables={}; mats=[]; coeff={}; eq=[]
for B in blocks.values():
    M=S.zeros(len(B))
    for l,p in enumerate(B):
        for m,q in enumerate(B[:l+1]):
            u,v=p,q; orb=[]
            for _ in range(3):
                orb.append(tuple(sorted((u,v))))
                u,v=rot(u),rot(v)
            z=variables.setdefault(min(orb),S.Symbol('u'+str(len(variables))))
            M[l,m]=M[m,l]=z
            h=key(p[0],q[0],p[1],q[1])
            coeff[h]=coeff.get(h,0)+(1 if l==m else 2)*z
    eq.extend(M*S.ones(len(B),1))
    mats.append(M)
for g in mons(k-1):
    w=math.factorial(k-1)//math.prod(math.factorial(i) for i in g)
    for i in range(3):
        a=add(g,E[i])
        for j in [i,(i-1)%3]:
            h=key(j,j,a,a); coeff[h]=coeff.get(h,0)-w
        for j in range(i):
            h=key(i,j,a,add(g,E[j])); coeff[h]=coeff.get(h,0)+2*w
eq+=list(coeff.values())
f=list(variables.values())
while eq:
    su=dict(zip(f,next(iter(S.linsolve(eq,f)))))
    mats=[M.xreplace(su) for M in mats]
    f=sorted(set.union(*(M.free_symbols for M in mats)),key=str)
    eq=[]
    for M in mats:
        for i,j in it.combinations(range(M.rows),2):
            if M[i,i]!=0 and (M[i,i]*M[j,j]-M[i,j]**2).expand()==0:
                eq.extend((M[i,i]*M[:,j]-M[i,j]*M[:,i]).applyfunc(S.expand))
    eq=list({u for u in eq if u!=0})

I=[next(i for i,M in enumerate(mats) if M.rows==n) for n in (9,11)]
A=[]
for i in I:
    M=mats[i]
    terms=[M.xreplace(dict.fromkeys(f,0))]+[M.diff(z) for z in f]
    piv=S.Matrix.vstack(*terms).rref()[1]
    A.append(np.array([m.extract(piv,piv).tolist() for m in terms],float))
mid=np.array([-25,-10,-23,-19,3,2])/12
best=None
for den in (1,2,3,4,6,12):
    grids=[range(round(q*den)-2,round(q*den)+3) for q in mid]
    for ns in it.product(*grids):
        v=np.r_[1.,np.array(ns)/den]
        ds=[np.linalg.eigvalsh(np.tensordot(v,a,axes=1)) for a in A]
        if min(d[0] for d in ds)<-1e-8: continue
        r=[S.Rational(n,den) for n in ns]
        score=sum(w*np.sum(d>1e-8) for w,d in zip((1,3),ds)),sum(abs(n) for n in ns)
        if best is None or score<best[0]: best=score,r
    if best: break
assert best is not None
print('parameters', list(zip(f,best[1])))
r=dict(zip(f,best[1]))
for i in I:
    B=list(blocks.values())[i]; M=mats[i].xreplace(r)
    piv=list(M.rref()[1]); H=M.extract(piv,piv)
    dets=[H[:j,:j].det() for j in range(1,len(piv)+1)]
    assert all(v>0 for v in dets)
    print('key',list(blocks)[i], 'order',B)
    d=S.ilcm(*(v.q for v in M))
    print('scale',d,'scaled lower triangle')
    for j in range(M.rows): print(*list((d*M)[j,:j+1]))
    print('pivots',piv,'positive leading determinants',dets)
```
