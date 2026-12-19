```python
import itertools as it
from collections import Counter
from functools import lru_cache
import numpy as np

# Every run is independent. A point of K = C4 x C2 is encoded x+4*y.
# Compute Kneser costs for every individual subgroup, not just its order.
def tables(ny):
    N = 4*ny
    V = np.arange(1<<N,dtype=np.int32)
    pc = np.array([int(x).bit_count() for x in V],dtype=np.uint8)
    add = np.array([[(x+y)%4+4*((x//4+y//4)%ny) for y in range(N)]
                    for x in range(N)],dtype=np.uint16)
    tr = np.zeros((N,1<<N),dtype=np.uint16)
    for i in range(N):
        p=1<<i
        tr[:,p:2*p]=tr[:,:p] | (np.uint16(1)<<add[:,i:i+1])
    S=np.zeros((1<<N,N+1),dtype=np.uint16)
    S[:,0]=1
    for i in range(N):
        p=1<<i
        S[p:2*p,1:]=S[:p,1:] | tr[i,S[:p,:-1]]
    Hs=[h for h in range(1,(1<<N)-1,2)
        if int(pc[h]) in (1,2,4,8) and all(tr[i,h]==h for i in range(N) if h>>i&1)]
    costs=[]
    indices=[]
    for h in Hs:
        proj=sum(((V&c)!=0).astype(np.int16) for c in set(tr[:,h].tolist()))
        tab=np.zeros((N+1,N+1),dtype=np.int16)
        for k in range(N+1):
            tab[k,:k+1]=proj[S[pc==k,:k+1]].min(axis=0)-1
        q=N//int(pc[h])
        if not any(q==a and np.array_equal(tab,b) for a,b in zip(indices,costs)):
            indices.append(q)
            costs.append(tab)
    return np.stack(costs,axis=-1),np.array(indices),S,pc

outer,Q,S,pc=tables(4)
inner,R,_,_=tables(2)
z=np.zeros((17,17),dtype=bool)
for s in range(17):
    z[s,:s+1]=np.all(S[pc==s,:s+1]&1,axis=0)
print("distinct size-bound tables, outer and kernel indices:",Q.tolist(),R.tolist(),flush=True)

maps=np.array([[(a*(i%3)+b*(i//3)+u)%3+3*((c*(i%3)+d*(i//3)+v)%3)
                for i in range(9)]
               for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3
               for u,v in it.product(range(3),repeat=2)],dtype=np.int16)
P=np.zeros((len(maps),512),dtype=np.int16)
for i in range(9):
    p=1<<i
    P[:,p:2*p]=P[:,:p] | (1<<maps[:,i:i+1])
@lru_cache(None)
def orientations(groups):
    out=[]
    def visit(k,free,stab,seq):
        if k==len(groups):
            out.append(seq)
            return
        seen=set()
        for I in it.combinations([i for i in range(9) if free>>i&1],groups[k]):
            h=sum(1<<i for i in I)
            if h in seen:continue
            orb=P[stab,h]
            seen.update(orb.tolist())
            visit(k+1,free^h,stab[orb==h],seq+I)
    visit(0,511,np.arange(len(P)),())
    return np.array(out,dtype=np.int16)
def parts(left,top,slots):
    if not left:
        yield ()
    elif slots:
        for x in range(min(left,top),(left+slots-1)//slots-1,-1):
            for r in parts(left-x,x,slots-1):
                yield (x,)+r
@lru_cache(None)
def comp(m):
    return np.array([tuple(y-x-1 for x,y in zip((-1,)+c,c+(12+m-1,)))
                     for c in it.combinations(range(12+m-1),m-1)],dtype=np.int16)

def consistent(equations,m):
    # Value 1 in bit zero is the RHS; all higher bits are coefficients.
    base=[0]*(m+1)
    for t in equations:
        t=int(t)
        while t>1:
            h=t.bit_length()-1
            if not base[h]:
                base[h]=t
                break
            t^=base[h]
        if t==1:return False
    return True

def split_equations(s,J,mix):
    # mix[i] lies on the opposite side to the rest of original fiber i.
    # This run needs at most one split, but both labelled sides are retained
    # through unknown parity b_i. The second side has parity b_i+1.
    m=len(s)
    lhs=2*((J%2) @ (1<<np.arange(m,dtype=np.int32)))
    changes=[i for i,k in enumerate(mix) if k]
    assert len(changes)<=1
    good=[np.zeros(len(J),dtype=bool),np.zeros(len(J),dtype=bool)]
    if not changes:
        C=sum(inner[k,J[:,i]] for i,k in enumerate(s))
        good[1]=np.all(C>=R-1,axis=1)
    else:
        i,=changes
        a,b=s[i]-mix[i],mix[i]
        C=sum(inner[k,J[:,h]] for h,k in enumerate(s) if h!=i)
        for t in range(b+1):
            j=J[:,i]-t
            ix=np.flatnonzero((j>=0)&(j<=a))
            good[1^(t&1)][ix] |= np.all(C[ix]+inner[a,j[ix]]+inner[b,t]>=R-1,axis=1)
    return [(g,lhs+rhs) for rhs,g in enumerate(good) if g.any()]

counts=Counter()
stuck=Counter()
small=[]
for s in parts(25,8,9):
    m=len(s)
    rows=orientations(tuple(len(list(g)) for _,g in it.groupby(s)))
    L=np.array(s,dtype=np.int16)
    J=comp(m)
    J=J[np.all(J<=L,axis=1)]
    C=sum(outer[k,J[:,i]] for i,k in enumerate(s))
    possible=C<Q-1
    fixed=np.all((J%4==0)&z[L[None,:],J],axis=1)
    universal=~possible.any(axis=1)|fixed
    valid=((rows%3 @ J.T)%3==0)&((rows//3 @ J.T)%3==0)
    keep=~valid[:,universal].any(axis=1)
    rows,valid=rows[keep],valid[keep]
    if not len(rows):continue
    counts[m,"residual"]+=len(rows)
    active=(J>0)&(J<L)
    weights=np.prod(np.where(active,2,1+L),axis=1,dtype=np.int64)
    ix=np.flatnonzero(~possible[:,Q>2].any(axis=1))
    ix=ix[np.argsort(weights[ix],kind="stable")]
    chosen=np.full(len(rows),-1,dtype=int)
    if len(ix):
        ok=valid[:,ix]
        h=ok.any(axis=1)
        chosen[h]=ix[ok[h].argmax(axis=1)]
    pure=(0,)*m
    cache={pure:split_equations(s,J,pure)}
    for row,v,h in zip(rows,valid,chosen):
        anchored=h>=0
        counts[m,"anchored"]+=int(anchored)
        mixes=[pure]
        extra=None
        if anchored:
            ls=[i for i in range(m) if not active[h,i] and s[i]>1]
            assert len(ls)<=1
            if ls:
                i=ls[0]
                for b in range(1,s[i]//2+1):
                    a=list(pure);a[i]=b
                    mixes.append(tuple(a))
            extra=2*sum((int(j)&1)<<i for i,j in enumerate(J[h]))
        anylive=False
        for mix in mixes:
            if mix not in cache:cache[mix]=split_equations(s,J,mix)
            # If this anchor's stabilizer is index two, its sumset is
            # one whole side; the anchor must land on the nonzero side.
            e0=[] if not anchored else [extra+(1^(sum(mix[i] for i in range(m) if J[h,i]==s[i])&1))]
            eq=e0+[int(a) for g,code in cache[mix] for a in np.unique(code[v&g])]
            ok=consistent(eq,m)
            anylive|=ok
            counts[m,"tested splits"]+=1
            if not any(mix):
                counts[m,"pure infeasible"]+=int(not ok)
            if ok:
                stuck[anchored,s[0],bool(any(mix))]+=1
                if anchored and len(small)<10:
                    small.append((s,row.tolist(),mix,J[h].tolist()))
        if anchored and not anylive:
            counts[m,"entire profile excluded"]+=1

assert sum(counts[m,"residual"] for m in range(4,10))==18449
assert sum(counts[m,"anchored"] for m in range(4,10))==6079
print("support: residual, anchored, parity split systems, pure systems inconsistent, entire anchored profiles excluded")
for m in range(4,10):
    print(m,[counts[m,k] for k in ("residual","anchored","tested splits","pure infeasible","entire profile excluded")])
print("consistent relaxed systems by (anchored, richest, genuinely split):",sorted(stuck.items()))
print("first unresolved anchored systems (not candidates):",small)
```
