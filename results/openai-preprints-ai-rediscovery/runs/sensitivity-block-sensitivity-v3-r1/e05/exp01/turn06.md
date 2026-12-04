```python
import numpy as np
from fractions import Fraction as F
from math import lcm
from scipy.optimize import linprog

def gl5reps():
    G = [[0]]
    for _ in range(4):
        G = [p+[i^j for i in p] for p in G for j in range(1,16) if j not in p]
    G = np.array(G,np.uint32)
    inv = np.argsort(G,axis=1).astype(np.uint32)
    def images(m,p):
        out = np.zeros(len(p),np.uint32)
        for i in range(16):
            if (int(m)>>i)&1: out |= np.uint32(1)<<p[:,i]
        return out
    def move(m,p):
        out = np.zeros_like(m)
        for i,j in enumerate(p): out |= ((m>>i)&1)<<int(j)
        return out
    reps,stab=[],[]
    base=np.full(65536,-1,dtype=int)
    back=np.zeros(65536,dtype=int)
    for m in range(0,65536,2):
        if base[m]>=0: continue
        orb=images(m,G)
        v,ind=np.unique(orb,return_index=True)
        base[v]=len(reps); back[v]=ind
        reps.append(m); stab.append(G[orb==m])
    all16=np.arange(65536,dtype=np.uint32)
    tr=all16.copy()
    for a in range(1,16): tr=np.minimum(tr,move(all16,[i^a for i in range(16)]))
    cand=np.unique(tr)
    label=np.full((len(reps),65536),-1,dtype=int)
    ext=[]
    for k,H in enumerate(stab):
        lut=label[k]
        for h in cand:
            if lut[h]>=0: continue
            lut[tr[images(h,H)]]=int(h)
            ext.append(reps[k]|(int(h)<<16))
        lut[:]=lut[tr]
    ext=np.array(ext,np.uint32)
    canon=ext.copy()
    for a in range(1,32):
        p=[0]
        for j in range(1,32):
            if (a&j).bit_count()%2==0 and j not in p: p += [j^i for i in p]
        z=next(j for j in range(1,32) if (a&j).bit_count()%2)
        m=move(ext,np.argsort(p+[z^i for i in p]))
        lo,hi=m&65535,m>>16
        b=base[lo]; pm=inv[back[lo]]
        h=np.zeros_like(hi)
        for i in range(16): h |= ((hi>>i)&1)<<pm[:,i]
        canon=np.minimum(canon,np.array(reps,np.uint32)[b] | (label[b,h].astype(np.uint32)<<16))
    return np.unique(canon)

def bases():
    Hs,Z,S=[],[],[]
    def visit(s,h,z):
        if s:
            Hs.append(sum(1<<j for j in h)); Z.append(1<<z); S.append(s+[0]*(5-len(s)))
        for j in range(s[-1]+1 if s else 1,32):
            if j not in h: visit(s+[j],h+[i^j for i in h],z^j)
    visit([],[0],0)
    return np.array(Hs,np.uint32),np.array(Z,np.uint32),np.array(S,np.uint8)

R=gl5reps()
assert len(R)==1372
H,Z,S=bases()
x=np.arange(32)
top={t:(F(0),[]) for t in (1,2,3)}
for m in map(int,R):
    if not m: continue
    g=(m>>x)&1
    s=S[(m&H)==Z]
    D=(g[x[:,None]^x[None,:]]!=g[:,None]).astype(np.int8)
    C=D[:,s].sum(axis=2,dtype=np.int8)
    for t in top:
        # Normalize the OR sensitivity M to one: false rows get 1/t,
        # true rows one. Increasing t can only shrink this feasible set.
        costs=np.where(g,t,1)
        res=linprog(costs,A_ub=-C.T,b_ub=-np.ones(len(s)),method="highs")
        assert res.success
        w=[F(float(v)).limit_denominator(10**7) for v in res.x]
        den=lcm(*(v.denominator for v in w))
        a=np.array([int(v*den) for v in w],dtype=object)
        assert min(a)>=0 and min(a@C)>=den
        k=F(sum(int(i)*int(j) for i,j in zip(costs,a)),t*den)
        old,lst=top[t]
        if k>old: top[t]=(k,[hex(m)])
        if k==old: lst.append(hex(m))
for t,(v,T) in top.items():
    print("OR copies",t,"certified q/M <=",str(v),"maximizers",len(T),T[:10])
```
