```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from time import monotonic
import numpy as np
import sympy as sp

# Enumerate unrestricted (not necessarily circulant) vertices on the
# nonjoint side of the oriented residue inequality. A strict linear sublevel
# induces a connected vertex graph, so no starting vertices beyond v3 are
# needed. Work in the exact 24-dimensional consistent-marginal affine hull.
start = monotonic()
J = (1,1,-1,1)
eye = np.eye(25,dtype=np.int64)
marg = np.array([[eye[1+2*e],eye[2+2*e],eye[0]-eye[1+2*e]-eye[2+2*e]]
                 for e in range(4)])
P = np.zeros((4,3,3,25),dtype=np.int64)
for e in range(4):
    P[e,:2,:2] = eye[9+4*e:13+4*e].reshape(2,2,25)
    P[e,:2,2] = marg[e,:2]-P[e,:2,:2].sum(1)
    P[e,2,:2] = marg[(e+1)%4,:2]-P[e,:2,:2].sum(0)
    P[e,2,2] = marg[e,2]-P[e,2,:2].sum(0)
P=P.reshape(36,25)
tri = [np.array(s) for s in product((-1,1),repeat=3) if abs(sum(s))==1]
rows = list(P)
for s in product(tri,repeat=4):
    if s[0][0]<0: continue
    c=np.array([J[e]*np.outer(s[e],s[(e+1)%4]) for e in range(4)])
    rows.append(2*eye[0]-c.ravel()@P)
G=np.array(rows)
assert len(G)==684
loss=np.array([(2-j+i)%3 for e,i,j in product(range(4),range(3),range(3))])
def primitive(x):
    g=gcd(*map(int,x))
    return tuple(int(z)//g for z in x)
def coords(p):
    p=np.array(p,dtype=np.int64).reshape(4,3,3)
    d=p[0].sum()
    x=np.r_[d,p.sum(2)[:,:2].ravel(),p[:,:2,:2].ravel()]
    assert np.array_equal(P@x,p.ravel()) and (G@x).min()>=0
    return x
def energy(p):
    return F(int(np.array(p)@loss),sum(p[:9]))

# 24 physical relabelings preserving this particular residue cost.
ix=np.arange(36).reshape(4,3,3)
perms=[]
for h,c,rev in product(range(4),range(3),(False,True)):
    t=np.empty_like(ix)
    for e,i,j in product(range(4),range(3),range(3)):
        if rev: t[(h-1-e)%4,(c-j)%3,(c-i)%3]=ix[e,i,j]
        else: t[(h+e)%4,(c+i)%3,(c+j)%3]=ix[e,i,j]
    perms.append(t.ravel())
perms=np.array(perms)
assert np.all(loss[perms]==loss)
def orbit(p):
    return {tuple(row.tolist()) for row in np.asarray(p)[perms]}
def canonical(p):
    return min(orbit(p))

class Budget(Exception): pass
def rays(A):
    A=np.array(list(dict.fromkeys(primitive(row) for row in A)),dtype=np.int64)
    piv=sp.Matrix(A.T.tolist()).to_DM().rref()[1]
    assert len(piv)==24
    I=sp.Matrix(A[list(piv)].tolist()).inv()
    V={}
    for j in range(24):
        col=list(I[:,j])
        d=lcm(*(int(a.q) for a in col))
        V[primitive([int(a*d) for a in col])]=((1<<24)-1)^(1<<j)
    left=[i for i in range(len(A)) if i not in piv]
    used=24
    while left:
        if monotonic()-start>255 or len(V)>6000:
            raise Budget(("tangent",len(A),used,len(V)))
        vs=list(V)
        assert max(max(map(abs,v)) for v in vs)<10**12
        scores=A[left]@np.asarray(vs,dtype=np.int64).T
        pos=(scores>0).sum(1); neg=(scores<0).sum(1)
        k=min(range(len(left)),key=lambda i:(int(pos[i]*neg[i]),int(neg[i])))
        left.pop(k)
        s=scores[k]
        new={v:(V[v]|((1<<used) if sv==0 else 0))
             for v,sv in zip(vs,s) if sv>=0}
        if pos[k] and neg[k]:
            inc=[0]*used
            for j,v in enumerate(vs):
                c=V[v]
                while c:
                    b=c&-c; inc[b.bit_length()-1]|=1<<j; c^=b
            for i in np.flatnonzero(s<0).tolist():
                for j in np.flatnonzero(s>0).tolist():
                    a,b=vs[i],vs[j]
                    c=common=V[a]&V[b]
                    if c.bit_count()<22: continue
                    others=((1<<len(vs))-1)^((1<<i)|(1<<j))
                    while c and others:
                        bit=c&-c; others&=inc[bit.bit_length()-1]; c^=bit
                    if not others:
                        u,v=int(s[j]),-int(s[i])
                        z=primitive([u*t+v*w for t,w in zip(a,b)])
                        new[z]=common|(1<<used)
        V=new; used+=1
    assert (A@np.asarray(list(V)).T).min()>=0
    return list(V)

root=canonical(tuple((j-i)%3 for e,i,j in product(range(4),range(3),range(3))))
queue=deque([root]); seen={root}; processed=[]
boundary=set(); hist=Counter(); degrees=Counter()
try:
    while queue:
        p=queue.popleft()
        x=coords(p); g=G@x
        ray=rays(G[g==0,1:])
        degrees[len(ray)]+=1
        for v in ray:
            v=np.array(v,dtype=np.int64)
            h=G[:,1:]@v
            idx=np.flatnonzero(h<0)
            assert len(idx)>0
            k=int(idx[0])
            for i in idx[1:].tolist():
                if int(g[i])*int(-h[k])<int(g[k])*int(-h[i]): k=i
            assert g[k]>0
            y=primitive(x*int(-h[k])+np.r_[0,v]*int(g[k]))
            q=primitive(P@np.array(y))
            if energy(q)<2:
                q=canonical(q)
                if q not in seen: seen.add(q); queue.append(q)
            else: boundary.add(canonical(q))
        processed.append(p)
        hist[(energy(p),sum(p[:9]))]+=len(orbit(p))
        if len(processed)<=6 or len(processed)%20==0:
            print("classes processed / queued; energy, tight constraints, degree:",
                  len(processed),len(queue),str(energy(p)),int(sum(g==0)),len(ray),
                  flush=True)
except Budget as ex:
    print("Stopped before completion:",ex,flush=True)
print("Exhaustive in strict sublevel:",len(processed)==len(seen),
      "processed classes",len(processed),"total strict vertices processed",sum(hist.values()),
      "boundary/exterior neighbor classes",len(boundary),flush=True)
print("Histogram (loss, probability denominator):",
      sorted((str(a),b,n) for (a,b),n in hist.items()),"degrees",sorted(degrees.items()))
for p in sorted(seen)[:60]:
    print("nonjoint vertex: orbit,loss,d, four oriented 3x3 tables row-major:",
          len(orbit(p)),str(energy(p)),sum(p[:9])," ".join(
              ",".join(map(str,p[j:j+9])) for j in range(0,36,9)))
```
