```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# Three active columns: the three thin columns are identically 2. Partition
# the whole stratum by its sorted row/column surplus totals, NOT by sampling
# tables. Compute cuts valid for every table within each partition class.
# Try to cover all additive C9^5 labels using these common margins.
start = time.monotonic()
@lru_cache(None)
def comp(s,caps):
    if not caps:
        return ((),) if s==0 else ()
    return tuple((v,)+u for v in range(max(0,s-sum(caps[1:])),min(s,caps[0])+1)
                 for u in comp(s-v,caps[1:]))
def parts(n,hi,lo):
    return [v for v in comp(37,(hi,)*n) if min(v)>=lo and tuple(sorted(v,reverse=True))==v]

rows,cols = parts(4,18,0),parts(3,24,1)
def clump(ps):
    d={}
    for p in ps:
        d.setdefault(tuple(v//6 for v in p),[]).append(p)
    return list(d.values())

MI = np.array([[(m>>i)&1 for i in range(4)] for m in range(1,16)],dtype=np.int16)
MJ = np.array([[(m>>i)&1 for i in range(6)] for m in range(64)],dtype=np.int16)
ni,nj,na = MI.sum(1), MJ.sum(1), MJ[:,:3].sum(1)
base = (2*ni[:,None]*nj).astype(np.int16)
def rowlb(group):
    r=np.array(group)
    return ((r@MI.T).min(0),np.max(r,axis=0),
            np.stack([(np.maximum(0,r-6*(3-k))@MI.T).min(0) for k in range(4)],axis=1)[:,na])
def collb(group):
    c=np.array(group)
    return ((c@MJ[:,:3].T).min(0),np.max(c,axis=0),
            np.stack([(np.maximum(0,c-6*(4-k))@MJ[:,:3].T).min(0) for k in range(5)])[ni])

D = [(np.arange(3**n)[:,None]//(3**np.arange(n)))%3 for n in range(9)]
wr,wc=3**np.arange(3),3**np.arange(5)
neg=(-D[8]%3)@(3**np.arange(8))
def spaces(n,k):
    out=[]
    for piv in combinations(range(n),k):
        free=[(i,j) for i in range(k) for j in range(piv[i]+1,n) if j not in piv]
        for vals in product(range(3),repeat=len(free)):
            b=np.zeros((k,n),dtype=int)
            for i,j in enumerate(piv): b[i,j]=1
            for (i,j),v in zip(free,vals): b[i,j]=v
            out.append((D[k]@b%3)@(3**np.arange(n)))
    return np.array(out)
P=[spaces(5,k) for k in range(4)]
radd=((D[3][:,None]+D[3])%3)@wr
Ws=[]
for d in range(4):
    gr=[]
    for w in spaces(3,3-d):
        co=radd[:,w]
        reps=np.unique(co.min(1))
        gr.append((reps,(1<<co).sum(1)))
    Ws.append(gr)
def kernel(h):
    if h[0]: return False
    bits=(h|h[neg]).reshape(243,27)@(1<<np.arange(27))
    for d,gr in enumerate(Ws):
        for reps,masks in gr:
            if bits[0]&masks[0]: continue
            full=((bits[:,None]&masks[reps])!=0).all(1)
            for p in P[d][~full[P[d]].any(1)]:
                opts=[reps[(bits[p[3**i]]&masks[reps])==0] for i in range(d)]
                for v in product(*opts):
                    s=(D[d]@D[3][np.array(v,dtype=int)]%3)@wr
                    if not (bits[p]&masks[s]).any(): return True
    return False

@lru_cache(None)
def rowdata(top):
    rs=3*np.array(comp(15,tuple((12+v)//3 for v in top)),dtype=np.int16)
    return rs@MI.T,(rs[:,:3]//3%3)@wr
@lru_cache(None)
def coldata(top):
    cs=3*np.array(comp(15,tuple((8+v)//3 for v in top)+(2,)*3),dtype=np.int16)
    return cs@MJ.T-45,(cs[:,:5]//3%3)@wc
def common(R,C):
    ri,rt,rl=R
    cj,ct,cl=C
    lower=base+np.maximum(np.maximum(rl,cl),ri[:,None]+cj-37)
    rr,rid=rowdata(tuple(map(int,rt)))
    cc,cid=coldata(tuple(map(int,ct)))
    h=np.zeros(6561,dtype=bool)
    # Row cap bounds after imposing ALL column cuts. Compress duplicate
    # row requirements by residue only after testing their actual totals.
    for t in range(0,len(cc),64):
        v=cc[t:t+64]
        lim=(lower[None,:,:]-v[:,None,:]).min(2)
        ok=np.ones((len(v),len(rr)),dtype=bool)
        for k in range(15):
            ok &= rr[:,k]<=lim[:,k,None]
        if ok.any(): h[(27*cid[t:t+64,None]+rid)[ok]]=True
    return h

def exists(r,c):
    # Gale's capacitated cuts for surplus 0..6 on the active rectangle.
    return all(sum(r[:k])<=sum(min(6*k,v) for v in c) for k in (1,2,3))
rg,cg=clump(rows),clump(cols)
rd=[rowlb(g) for g in rg]
cd=[collb(g) for g in cg]
cases=sorted(((i,j) for i in range(len(rg)) for j in range(len(cg))),
             key=lambda ij:-len(rg[ij[0]])*len(cg[ij[1]]))
stats,profiles=Counter(),Counter()
example={}
for i,j in cases:
    if time.monotonic()-start>247: break
    valid=sum(exists(r,c) for r in rg[i] for c in cg[j])
    if not valid: continue
    h=common(rd[i],cd[j])
    status="common 9-margins" if h[0] else ("needs refinement" if kernel(h) else "kernel excluded")
    stats[status]+=1
    profiles[status]+=valid
    if status not in example:
        print("first",status,"row/col bin (floor surplus /6)",tuple(v//6 for v in rg[i][0]),
              tuple(v//6 for v in cg[j][0]),"feasible sorted total profiles",valid,
              "guaranteed ternary margin residues",int(h.sum()),flush=True)
        example[status]=1
print("processed nonempty bins",dict(stats),"certified/unresolved feasible sorted profiles",
      dict(profiles),"reached end", (i,j)==cases[-1],"candidate bins before feasibility",len(cases))
```
