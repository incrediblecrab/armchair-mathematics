```python
import numpy as np
from itertools import combinations
from fractions import Fraction
from math import lcm
from collections import Counter
from scipy.optimize import linprog

def rank5_reps():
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

# A basis S is minimal precisely when g is 1 on its sum and 0
# on every other point of its span. Precompute both masks.
def bases(r):
    spans, targets, sets=[],[],[]
    def visit(S,H,z):
        if S:
            spans.append(sum(1<<a for a in H))
            targets.append(1<<z)
            sets.append(S+[0]*(r-len(S)))
        for j in range(S[-1]+1 if S else 1,1<<r):
            if j not in H: visit(S+[j],H+[i^j for i in H],z^j)
    visit([],[0],0)
    return np.array(spans,np.uint32), np.array(targets,np.uint32), np.array(sets,np.uint8)

R=rank5_reps()
assert len(R)==1372
span,z,sets=bases(5)
x=np.arange(32)
hist=Counter()
best=Fraction(0)
for m in map(int,R):
    S=sets[(span & m)==z]
    if not len(S): continue
    g=(m>>x)&1
    D=(g[x[:,None]^x[None,:]]!=g[:,None]).astype(np.int8)
    # Column j charges exactly its total sensitivity cost at each row.
    C=D[:,S].sum(axis=2,dtype=np.int8)
    res=linprog(np.ones(32),A_ub=-C.T,b_ub=-np.ones(len(S)),method="highs")
    assert res.success
    w=[Fraction(float(i)).limit_denominator(10**6) for i in res.x]
    den=lcm(*(a.denominator for a in w))
    wnum=[int(a*den) for a in w]
    assert min(wnum)>=0
    assert min(np.array(wnum,dtype=object) @ C)>=den
    k=sum(w)
    hist[k]+=1
    if k>best:
        best=k; top=[]
    if k==best:
        primal=[(S[j].tolist(),str(Fraction(float(-t)).limit_denominator(10**6)))
                for j,t in enumerate(res.ineqlin.marginals) if t < -1e-8]
        top.append((hex(m),primal))
print("exact-dual upper factors for continuous packing / max sensitivity, rank <= 5:")
print([(str(a),hist[a]) for a in sorted(hist,reverse=True)[:12]])
print("maximizers",len(top),"first three with candidate primal",top[:3])
```
