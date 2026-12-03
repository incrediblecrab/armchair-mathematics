```python
from fractions import Fraction as F
from collections import deque
from itertools import product
from functools import lru_cache

# Recover the change of active-state coordinates without guessing its poles.
# T[j,k,l ; a,b,c] maps ZQ weights to QZ weights, with c,l the zeta gaps.
def recover(H,r):
    y,s = r/(1+r),1/(1+r)
    tri = [[(a,b,h-a-b) for a in range(h+1) for b in range(h-a+1)]
           for h in range(H+1)]
    idx = [{x:i for i,x in enumerate(z)} for z in tri]
    basis = [{} for _ in tri]
    queue = deque()
    @lru_cache(None)
    def ops(h,u,v):
        h2=h+v-u
        out=[]
        for side in range(2):
            for j,k,g in tri[h]:
                edges=[]
                for e,mid in product((0,1),repeat=2):
                    p,q,dg=(e,v,e-u) if not side else (u,e,v-e)
                    jj,kk,gg=j+mid-p,k+q-mid,g+dg
                    if min(jj,kk,gg)<0:
                        continue
                    w=(1 if p and not j else y)*(1 if not q and not k else s)
                    edges.append((idx[h2][jj,kk,gg]+side*len(tri[h2]),w))
                out.append(edges)
        return out
    def insert(h,V):
        m=len(tri[h])
        for i in range(m):
            if V[i]:
                t=V[i]
                if i not in basis[h]:
                    V=[F(x)/t for x in V]
                    basis[h][i]=V
                    queue.append((h,V))
                    return
                V=[x-t*z for x,z in zip(V,basis[h][i])]
        assert not any(V),("no exact intertwiner",h)
    insert(0,[1,r])
    while queue:
        h,V=queue.popleft()
        for u,v in product((0,1),repeat=2):
            h2=h+v-u
            if not 0<=h2<=H:
                continue
            W=[0]*(2*len(tri[h2]))
            for t,edges in zip(V,ops(h,u,v)):
                if t:
                    for j,w in edges:
                        W[j]+=t*w
            insert(h2,W)
    series={}
    for h,bas in enumerate(basis):
        m=len(tri[h])
        assert len(bas)==m
        for i in reversed(range(m)):
            V=bas[i]
            for j in range(i+1,m):
                if V[j]:
                    t=V[j]
                    V=[x-t*z for x,z in zip(V,bas[j])]
            bas[i]=V
            for z,t in zip(tri[h],V[m:]):
                if t: series[tri[h][i]+z]=t
    return series

def factor(P,mon,c,H):
    out=P.copy()
    for k,v in P.items():
        z=tuple(x+y for x,y in zip(k,mon))
        if sum(z[:3])<=H:
            out[z]=out.get(z,0)-c*v
            if not out[z]:
                del out[z]
    return out

names="ABCUVW"
def monomial(key):
    return "".join(x if n==1 else x+str(n) for x,n in zip(names,key) if n) or "1"
def exps(name):
    return tuple(name.count(c) for c in names)

H=6
for r in (F(2,3),F(3,2)):
    P=recover(H,r)
    print("r",r,"exact kernel entries (nonzero)",len(P),flush=True)
    for name,c in (("AV",1),("BW",1),("CU",1),("AW",r)):
        P=factor(P,exps(name),c,H)
    print("after removing four proposed poles:")
    for h in range(H+1):
        print(h,[(monomial(k),str(v)) for k,v in sorted(P.items()) if sum(k[:3])==h][:24])
    P=factor(P,exps("CW"),1,H)
    print("after removing additional CW pole:")
    for h in range(H+1):
        print(h,[(monomial(k),str(v)) for k,v in sorted(P.items()) if sum(k[:3])==h][:24])
```
