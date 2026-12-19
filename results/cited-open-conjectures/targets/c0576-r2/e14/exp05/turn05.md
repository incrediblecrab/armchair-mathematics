```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import factorial, prod, lcm
import numpy as np
import sympy as sp

E=255
def sub(f,g): return f&g==f
lines={225}
for i,j in combinations(range(1,8),2):
    m=sum(1<<(k-1) for k in (i,j,i^j))
    if not sub(m,225): lines.add(m)
lines.update(128|(1<<(i-1)) for i in (2,3,4,5))
def primal(m):
    return m.bit_count() if m.bit_count()<2 else 2 if any(sub(m,l) for l in lines) else 3
r=[m.bit_count()-3+primal(E^m) for m in range(256)]
F=[f for f in range(256) if all(r[f|i]>r[f] for i in (1<<j for j in range(8)) if not f&i)]
T=[13,30,44,76,140]; H=[62,94,77,108,173,204]
cuts=[(p,b,[f for f in F if r[f]==r[p]+1 and sub(p,f) and sub(f,b)])
      for p in F for b in F if sub(p,b) and r[b]-r[p]==2]
cuts.sort(key=lambda c:(c[:2]!=(30,E),c[:2]))
grid=np.array(list(product(range(7),repeat=5)),dtype=np.int64)
data=bytearray()
for u,v in product(range(1,4),repeat=2):
    z={f:u*sub(3,f)+v*sub(12,f) for f in F}
    z.update({31:5,158:5,E:8}); z.update(dict.fromkeys(T+H,0))
    lo=np.zeros((len(grid),6),dtype=np.int64); caps={}; valid=np.ones(len(grid),dtype=bool)
    for p,b,mid in cuts:
        w=Counter(mid); w[p]-=len(mid)-1; w[b]-=1
        lhs=sum(w[f]*z[f] for f in w)+sum(w[f]*grid[:,j] for j,f in enumerate(T) if w[f])
        if b in H:
            j=H.index(b); lo[:,j]=np.maximum(lo[:,j],lhs)
        else:
            s=tuple(j for j,f in enumerate(H) if w[f])
            if s: caps[s]=np.minimum(caps.get(s,100),-lhs)
            else: valid &= lhs<=0
    valid &= (lo<=6).all(axis=1)
    for s,cap in caps.items(): valid &= lo[:,s].sum(axis=1)<=cap
    sets=list(caps)
    idx=[[k for k,s in enumerate(sets) if j in s] for j in range(6)]
    for n in np.flatnonzero(valid):
        h=lo[n].tolist()
        free=[int(np.broadcast_to(caps[s],(len(grid),))[n])-sum(h[j] for j in s) for s in sets]
        prefix=bytes([u,v]+grid[n].tolist())
        def visit(j):
            if j==6:
                data.extend(prefix); data.extend(h); return
            base=h[j]; ks=idx[j]; mx=min([6-base]+[free[k] for k in ks])
            for inc in range(mx+1):
                h[j]=base+inc; visit(j+1)
                if inc<mx:
                    for k in ks: free[k]-=1
            for k in ks: free[k]+=mx
            h[j]=base
        visit(0)
rows=np.frombuffer(data,dtype=np.uint8).reshape(-1,13).astype(np.int64)
z={g:rows[:,0]*sub(3,g)+rows[:,1]*sub(12,g) for g in F}
for j,g in enumerate(T+H,2): z[g]=rows[:,j]
for g,val in ((31,5),(158,5),(E,8)): z[g]=np.full(len(rows),val,dtype=np.int64)
S=sorted([3,12]+T+H+[31,158,E],key=lambda x:(r[x],x))
t={}
for g in S: t[g]=z[g]-sum(t[f] for f in t if sub(f,g))
Q=np.ones(len(rows),dtype=np.int64); V=np.zeros_like(Q)
B={}; P={}
for f in S:
    b=p=np.ones_like(Q)
    for j in range(1,5):
        b=b*(t[f]-j+1)//j; p=p*t[f]
        B[f,j]=b; P[f,j]=p
def adm(fs):
    for k in range(1,len(fs)+1):
        for q in combinations(fs,k):
            g=0
            for f in q: g |= f
            if r[g]<=k: return False
    return True
for k in range(1,5):
    for fs in combinations_with_replacement(S,k):
        if adm(fs):
            m=Counter(fs)
            Q+=(-1)**k*prod(B[f,j] for f,j in m.items())
            if k==4: V+=(24//prod(factorial(j) for j in m.values()))*prod(P[f,j] for f,j in m.items())

# On [12,255] the five rank-three covers partition the outside points.
# Reserve each cover's singleton lower bound before packing the remaining
# eight hyperplane inequalities. Enumerate all dual packing vertices exactly.
HH=sorted(H+[31,158])
A=sp.Matrix([[int(sub(f,g)) for g in HH] for f in T])
vertices={(1,(0,)*len(HH))}
for k in range(1,6):
    for J in combinations(range(len(HH)),k):
        for I in combinations(range(5),k):
            a=A.extract(I,J)
            if not a.det(): continue
            y=a.inv()*sp.ones(k,1)
            if min(y)<=0 or max(A[:,list(J)]*y)>1: continue
            d=lcm(*(int(sp.denom(v)) for v in y))
            w=[0]*len(HH)
            for j,v in zip(J,y): w[j]=int(d*v)
            vertices.add((d,tuple(w)))
lower=np.column_stack([z[f]-z[12] for f in T])
cap=8-z[12]-lower.sum(axis=1)
res=np.column_stack([z[g]-z[12] for g in HH])-lower@np.array(A,dtype=np.int64)
vertices=sorted(vertices)
W=np.array([w for d,w in vertices],dtype=np.int64)
den=np.array([d for d,w in vertices],dtype=np.int64)
fail=res@W.T>cap[:,None]*den
nef=~fail.any(axis=1)
print("exact packing vertices",len(vertices),"denominators",sorted(Counter(den.tolist()).items()),
      "rejected",int((~nef).sum()))
assert nef.sum()==9113
for i in np.flatnonzero(nef&(V==0)&(Q<0)):
    print("zero-volume nef negative:",rows[i].tolist(),"V,Q",int(V[i]),int(Q[i]),
          "nonzero simplicial exponents",[(f,int(t[f][i])) for f in S if t[f][i]])
neg=(V>0)&(Q<0)
print("all 40 by Q",sorted(Counter(Q[neg].tolist()).items()))
# Expand a packing to include the reserved singleton demands and choose a
# small set of easily stated, fully integral inequalities covering all 40.
certs=[]
for j,(d,w) in enumerate(vertices):
    slack=d-np.array(A,dtype=np.int64)@np.array(w)
    terms=[(f,int(k)) for f,k in zip(T+HH,list(slack)+list(w)) if k]
    certs.append((d,terms))
remaining=neg.copy()
while remaining.any():
    j=max(range(len(vertices)),key=lambda j:(int((remaining&fail[:,j]).sum()),-certs[j][0],-len(certs[j][1])))
    n=int((remaining&fail[:,j]).sum()); assert n>0
    print("packing denominator and (mask,weight)",certs[j],"new negative big-score rows cut",n)
    remaining &= ~fail[:,j]
i=min(np.flatnonzero(neg),key=lambda i:(Q[i],-V[i]))
print("worst premature row",rows[i].tolist(),int(V[i]),int(Q[i]))
print("disjoint demands for masks 31 and 108",int(z[31][i]-z[12][i]),int(z[108][i]-z[12][i]),
      "from budget",int(8-z[12][i]),"intersection",31&108)
print("big nef equality t and largest V:")
eq=np.flatnonzero(nef&(Q==0)&(V>0)); i=eq[np.argmax(V[eq])]
print(rows[i].tolist(),int(V[i]),int(Q[i]),[(f,int(t[f][i])) for f in S if t[f][i]])
```
