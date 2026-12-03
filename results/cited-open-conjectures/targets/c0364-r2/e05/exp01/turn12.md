```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
sites = [(i,j) for i in range(8) for j in range(8-i)]
ix = {a:i for i,a in enumerate(sites)}
inside = [i for i,(u,v) in enumerate(sites) if min(u,v,7-u-v)>0]
rh = []
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for u,v in sites:
        Q = [(u+a,v+b),(u+c,v+d),(u,v),(u+a+c,v+b+d)]
        if all(p in ix for p in Q):
            rh.append([ix[p] for p in Q])
rh = np.array(rh)
def slack(h):
    return h[rh[:,0]]+h[rh[:,1]]-h[rh[:,2]]-h[rh[:,3]]
Af = slack(np.eye(len(sites),dtype=np.int64))
A = Af[:,inside]
assert A.shape==(63,15)

# Compress boundary-translation certificates across different faces. For
# a vertex h with 2h integral, r=(2h mod 2) on the 15 interior sites.
# A numerator displacement v of parity r gives an integer hive precisely
# when 2s >= -Av. This certificate persists for all larger slack vectors;
# it does not depend on the gaps or on which boundary face is considered.
# If a parity is excluded here it need not be checked on any higher-
# dimensional face, including faces not reached by the vertex-map sweep.
eqs = set()
for p in inside:
    inc=np.flatnonzero((rh[:,:2]==p).any(axis=1))
    other=np.where(rh[inc,0]==p,rh[inc,1],rh[inc,0])
    dx=np.array([sites[j] for j in other])-sites[p]
    for v in (dx[:,0],dx[:,1],dx.sum(axis=1)):
        a,b=inc[v>0],inc[v<0]
        assert len(a)==len(b)==2 and np.array_equal(Af[a].sum(axis=0),Af[b].sum(axis=0))
        for (u,w),(y,z) in [(a,b),(a[::-1],b),(b,a),(b[::-1],a)]:
            eqs.add((u,y,z,w))
J,X,Y,Z=np.array(sorted(eqs)).T  # S[J]=S[X]+S[Y]-S[Z]
def bitmask(b):
    return int.from_bytes(np.packbits(b,bitorder='little').tobytes(),'little')

@lru_cache(maxsize=40000)
def vertex_test(mask):
    ids=[j for j in range(63) if mask>>j&1]
    if len(ids)<15:
        return None
    # By Hadamard every 15x15 minor has absolute value <= 2^15.
    # Thus rank 15 over F_65537 is equivalent to rank 15 over Q,
    # also after removing a column. Coloops MUST be tight at the vertex.
    p=65537
    M=A[ids].T.copy()%p
    piv=[]
    k=0
    for j in range(len(ids)):
        nz=np.flatnonzero(M[k:,j])
        if not len(nz):
            continue
        i=int(nz[0])+k
        if i!=k:
            M[[k,i]]=M[[i,k]]
        v=M[k]*pow(int(M[k,j]),-1,p)%p
        M=(M-M[:,j,None]*v)%p
        M[k]=v
        piv.append(j)
        k+=1
        if k==15:
            break
    if k!=15:
        return None
    return tuple(ids[j] for i,j in enumerate(piv) if np.count_nonzero(M[i])==1)

perms=[]
loc={sites[i]:j for j,i in enumerate(inside)}
for pm in permutations(range(3)):
    fn=[]
    for i in inside:
        a,b=sites[i]
        t=(a,b,7-a-b)
        fn.append(loc[t[pm[0]],t[pm[1]]])
    perms.append(fn)
todo=set(range(1,1<<15))
cases=[]
while todo:
    m=min(todo)
    orbit={sum(1<<j for i,j in enumerate(f) if m>>i&1) for f in perms}
    todo.difference_update(orbit)
    cases.append((m,len(orbit)))
cases.sort(key=lambda t:(t[0].bit_count(),t[0]))
assert sum(c for _,c in cases)==32767

INF=1000
CAP=12
def propagate(lo,hi,res):
    lo,hi=lo.copy(),hi.copy()
    cols=None
    last=None
    while True:
        if np.any(lo>hi):
            return None,'interval_contradiction'
        mask=bitmask(lo==0)
        if mask!=last:
            cols=vertex_test(mask)
            last=mask
            if cols is None:
                return None,'not_a_vertex'
        if cols:
            hi[list(cols)]=0
        lower=np.where(hi[Z]==INF,-INF,lo[X]+lo[Y]-hi[Z])
        upper=np.where((hi[X]==INF)|(hi[Y]==INF),INF,hi[X]+hi[Y]-lo[Z])
        ll,hh=lo.copy(),hi.copy()
        np.maximum.at(ll,J,lower)
        np.minimum.at(hh,J,upper)
        ll+=(res-ll)%2
        hh=np.where(hh==INF,INF,hh-(hh-res)%2)
        if (ll>hh).any():
            return None,'interval_contradiction'
        # Forget large bounds rather than relying on any unbounded increase.
        ll=np.minimum(ll,CAP+res)
        hh=np.where(hh>CAP+res,INF,hh)
        if np.array_equal(ll,lo) and np.array_equal(hh,hi):
            return (ll,hh),None
        lo,hi=ll,hh

def rounds(r):
    ids=np.flatnonzero(r)
    signs=(2*((np.arange(1<<len(ids),dtype=np.int32)[:,None]>>np.arange(len(ids)))&1)-1)
    v=np.zeros((len(signs),15),dtype=np.int8)
    v[:,ids]=signs
    return v

stats,weighted=Counter(),Counter()
alive=[]
for m,size in cases:
    r=np.array([m>>i&1 for i in range(15)],dtype=np.int64)
    s=(A@r)%2
    state,why=propagate(s,np.full(63,INF,dtype=np.int64),s)
    if state is None:
        stats[why]+=1
        weighted[why]+=size
    else:
        alive.append((m,size,r,s,state))
print('All rank-seven denominator-two vertex parity classes, initial exact sieve:',
      len(cases),'orbits;',dict(stats),'weighted',dict(weighted),
      'still possible',len(alive),'orbits /',sum(q[1] for q in alive),'parities;',
      'elapsed',round(time.monotonic()-start,1),flush=True)

leaves=Counter()
open_cases=[]
sample=None
processed=0
for m,size,r,s,root in alive:
    if time.monotonic()-start>273:
        break
    V=rounds(r)
    req=np.maximum(-(V@A.T),0).astype(np.int16)
    stack=[root]
    nodes=0
    issue=None
    while stack:
        nodes+=1
        if nodes>100:
            issue=('node_limit',stack[-1])
            break
        lo,hi=stack.pop()
        good=(req<=lo).all(axis=1)
        if good.sum()>=4:
            leaves['four_integer_hives']+=1
            if sample is None:
                sample=(m,lo.tolist(),V[np.flatnonzero(good)[:4]].tolist())
            continue
        avail=(req<=hi).all(axis=1)
        if avail.sum()<4:
            # Try non-nearest integer values on one coordinate. Every
            # displacement is checked in the original 63 rhombus rows.
            extra=[]
            lo0=np.maximum(req-lo,0).sum(axis=1)
            for i in np.argsort(lo0)[:min(40,len(V))]:
                v=V[i]
                for j in range(15):
                    for step in (2,-2):
                        if abs(int(v[j])+step)<=1:
                            continue
                        w=v.copy()
                        w[j]+=step
                        extra.append(w)
            W=np.unique(np.array(extra,dtype=np.int16),axis=0)
            req2=np.maximum(-(W@A.T),0)
            if good.sum()+((req2<=lo).all(axis=1)).sum()>=4:
                leaves['four_with_extra_displacements']+=1
                continue
            can=(req2<=hi).all(axis=1)
            if avail.sum()+can.sum()<4:
                issue=('rounding_box', (lo,hi))
                break
            missing=np.maximum(req2[can]-lo,0)
        else:
            missing=np.maximum(req[avail]-lo,0)
        missing=missing[missing.any(axis=1)]
        order=(missing>0).sum(axis=1)*100+missing.sum(axis=1)
        best=missing[order.argmin()]
        j=int(np.flatnonzero(best)[0])
        u=int(lo[j])+2*((int(best[j])+1)//2)
        assert lo[j]<u<=hi[j] and u<=CAP+s[j]
        h1,l1=hi.copy(),lo.copy()
        h1[j],l1[j]=u-2,u
        for lb,ub in [(l1,hi),(lo,h1)]:
            st,why=propagate(lb,ub,s)
            if st is None:
                leaves[why]+=1
            else:
                stack.append(st)
    processed+=1
    if issue is None:
        stats['covered_by_vertex_rounding']+=1
        weighted['covered_by_vertex_rounding']+=size
    else:
        stats[issue[0]]+=1
        weighted[issue[0]]+=size
        if len(open_cases)<3:
            lb,ub=issue[1]
            open_cases.append((m,size,issue[0],nodes,lb.tolist(),np.flatnonzero(ub==0).tolist()))
print('Completed rounding cases',processed,'of',len(alive),'orbit counts',dict(stats),
      'actual parity counts',dict(weighted),'terminal certificates',dict(leaves),
      'sample four uniform displacements (mask, lower bound on twice slack, four numerator offsets)',sample,
      'first open parity cases (not counterexamples)',open_cases,
      'elapsed',round(time.monotonic()-start,1),flush=True)
```
