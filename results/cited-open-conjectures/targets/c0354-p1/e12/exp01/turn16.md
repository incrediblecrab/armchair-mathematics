```python
from math import comb, prod
from functools import cache
from pathlib import Path
import tempfile, gzip, json, hashlib, time
from itertools import product
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-deletion-radius17-", dir="."))
print("certificates:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(n,t):
    r,e = divmod(n-t,2)
    return (1 << e)*sum(C(n-e,i) for i in range(r+1))

@cache
def overlaps(n,k,l):
    # Literal l-sets meeting a specified k-set in exactly i points.
    h = tuple(C(k,i)*C(n-k,l-i) for i in range(min(k,l)+1))
    assert sum(h)==C(n,l)
    return h

def intersect_threshold(n,p,q,k,l):
    return max(p,k+l-n+q)

# Exact trade closure on material sets, without assuming the proposed
# family is shifted, invariant, or supplied by any other product. If an
# orbit pair has a conflict, averaging a literal conflicting pair under
# simultaneous block permutations gives occ(O) <= 1-occ(P). Hence each
# unit of feasible orbit flow pays one unit of possible outside weight.
def closure(widths, O, P, wo, wp, n,p,q):
    I,J=len(O),len(P)
    so,si=I+J,I+J+1
    total,base=sum(map(int,wo)),sum(map(int,wp))
    inf=min(total,base)+1
    assert max([inf]+list(map(int,wo))+list(map(int,wp)))<2**31
    mat=np.array(P,dtype=np.int16).reshape(J,len(widths))
    dims=np.array(widths,np.int16)
    ranks=mat.sum(axis=1)
    uu=[np.full(I,so,np.int32),I+np.arange(J,dtype=np.int32)]
    vv=[np.arange(I,dtype=np.int32),np.full(J,si,np.int32)]
    ww=[np.asarray(wo,np.int64),np.asarray(wp,np.int64)]
    for i,x in enumerate(O):
        minint=np.maximum(0,mat+np.array(x,np.int16)-dims).sum(axis=1)
        js=np.flatnonzero(minint<np.maximum(p,sum(x)+ranks-n+q)).astype(np.int32)
        uu.append(np.full(len(js),i,np.int32))
        vv.append(I+js)
        ww.append(np.full(len(js),inf,np.int64))
    G=csr_matrix((np.concatenate(ww),(np.concatenate(uu),np.concatenate(vv))),
                 shape=(si+1,si+1))
    ff=maximum_flow(G,so,si)
    R=G-ff.flow; R.eliminate_zeros()
    src=np.zeros(si+1,bool)
    src[breadth_first_order(R,so,return_predecessors=False)]=True
    value=int(ff.flow_value)
    assert int(G[src][:,~src].sum())==value and not src[si]
    fc=ff.flow.tocoo()
    e=(fc.row<I)&(fc.col>=I)&(fc.col<I+J)&(fc.data>0)
    u,v,z=fc.row[e],fc.col[e]-I,fc.data[e].astype(np.int64)
    cu=np.zeros(I,np.int64); cv=np.zeros(J,np.int64)
    np.add.at(cu,u,z); np.add.at(cv,v,z)
    assert (cu<=wo).all() and (cv<=wp).all() and int(z.sum())==value
    if len(u):
        X=np.array(O,np.int16)[u]
        Y=mat[v]
        assert (np.maximum(0,X+Y-dims).sum(axis=1)<
                np.maximum(p,X.sum(axis=1)+Y.sum(axis=1)-n+q)).all()
    # Independently recompute BOTH the neighbor set and the cost of the
    # positive relaxed optimizer, rather than calling a positive cut a win.
    ins=np.flatnonzero(src[:I])
    D=np.zeros(J,bool)
    for i in ins:
        x=O[i]
        D |= np.maximum(0,mat+x-dims).sum(axis=1)<np.maximum(p,sum(x)+ranks-n+q)
    gain=sum(int(wo[i]) for i in ins)-sum(int(wp[j]) for j in np.flatnonzero(D))
    assert gain==total-value
    cert=dict(outside=O,inside=P,transfers=list(zip(u.tolist(),v.tolist(),z.tolist())),
              chosen=ins.tolist(),deleted=np.flatnonzero(D).tolist(),gain=gain)
    return gain,cert

def run(p,q,r,seconds):
    deadline=min(start+275,time.monotonic()+seconds)
    n=p+q+17
    t=8-r
    m,v=p+2*r,q+2*t
    widths=(m,1,v)
    bench=[K(j,p)*K(n-j,q) for j in range(p,n-q+1)]
    B=max(bench)
    def inprod(x):
        k,z,h=x
        return k>=p+r and h<=t
    def wt(d,x):
        return prod(C(a,b) for a,b in zip(d,x))
    cells=[x for x in product(range(m+1),range(2),range(v+1))
           if p<=sum(x)<=n-q]
    P=[x for x in cells if inprod(x)]
    O=[x for x in cells if not inprod(x)]
    wp=[wt(widths,x) for x in P]
    assert sum(wp)==B
    @cache
    def onecost(x):
        # d(x) is the EXACT number of individual product members that
        # must be deleted upon inserting any particular member of orbit x.
        k,z,h=x
        d=0
        for l,b,j in P:
            threshold=intersect_threshold(n,p,q,k+z+h,l+b+j)-z*b
            if threshold<=0:
                continue
            g=overlaps(v,h,j)
            for i,num in enumerate(overlaps(m,k,l)):
                if num and threshold>i:
                    d+=num*sum(g[:threshold-i])
        return d
    costs={x:onecost(x) for x in O}
    levels=sorted(set(costs.values()))
    assert levels[0]>0
    def cut_at(c):
        eligible=[x for x in O if costs[x]<=c]
        return closure(widths,eligible,P,[wt(widths,x) for x in eligible],wp,n,p,q)
    # Exact first cost level for which the shared-price relaxation admits
    # positive gain. Below it, EVERY number of simultaneous replacements
    # fails. There is no upper limit on the size of the outside part.
    low,high=-1,len(levels)
    while high-low>1:
        mid=(low+high)//2
        gain,_=cut_at(levels[mid])
        if gain>0:
            high=mid
        else:
            low=mid
    good=levels[low] if low>=0 else 0
    val,goodcert=cut_at(good)
    assert val==0
    if high==len(levels):
        print("all literal trades closed",(n,p,q),B,flush=True)
        return
    first=levels[high]
    val,badcert=cut_at(first)
    assert val>0
    print("case",(n,p,q),"product",B,"minimum single-outsider price",levels[0],
          "last zero / first positive cost level",good,first,
          "all-literal eligible outsiders at last zero",
          sum(wt(widths,x) for x in O if costs[x]<=good),
          "first positive relaxation gain",val,flush=True)

    def anchor(x,c):
        # Condition on an actual outside set x of largest individual
        # price within a putative winner. Every remaining outside set
        # is compatible with x. Splitting each large block by membership
        # in x gives the FULL stabilizer, not a symmetry restriction.
        k,z,h=x
        dims=(k,m-k,1,h,v-h)
        oo=[]; pp=[]; wo=[]; wp0=[]
        for i,j,b,l,g in product(*(range(d+1) for d in dims)):
            y=(i+j,b,l+g)
            if not p<=sum(y)<=n-q:
                continue
            inter=i+l+b*z
            if inter<intersect_threshold(n,p,q,sum(x),sum(y)):
                continue
            cell=(i,j,b,l,g)
            if inprod(y):
                pp.append(cell);wp0.append(wt(dims,cell))
            elif costs[y]<=c:
                oo.append(cell);wo.append(wt(dims,cell))
        assert B-sum(wp0)==costs[x]==c
        gain,cert=closure(dims,oo,pp,wo,wp0,n,p,q)
        roof=gain-c
        cert.update(anchor=x,forced_deletion=c,blocks=dims,global_gain_bound=roof)
        return roof,cert

    # Process complete cost levels in increasing order. If a level closes,
    # every strict winner needs at least one even more expensive outsider:
    # this is a stability statement about unrestricted families, not just
    # a search over a cell-invariant class.
    anchored=[]
    obstruct=None
    certified_levels=0
    for c in levels[high:]:
        active=[x for x in O if costs[x]==c]
        # At p=q,r=t, reverse complement exchanges the two large blocks.
        if p==q and r==t:
            active=[x for x in active if x <= (v-x[2],1-x[1],m-x[0])]
        complete=True
        for x in active:
            if time.monotonic()>deadline:
                complete=False
                break
            roof,cert=anchor(x,c)
            anchored.append(cert)
            if roof>0:
                obstruct=(x,c,roof)
                complete=False
                break
        if not complete:
            nextcost=c
            break
        certified_levels+=1
    else:
        nextcost=None
    print("anchored search: additional complete price levels",certified_levels,
          "anchor flows",len(anchored),"minimum necessary deletion count",nextcost,
          "first inconclusive (head hits,free bit,tail hits), price, relaxation gain",
          obstruct,flush=True)

    # A directly reproducible near trade: insert the cheapest single set
    # and keep exactly those product sets compatible with it. The only
    # deleted sets are counted by the displayed hypergeometric formula.
    x=min(O,key=lambda z:(costs[z],z))
    literal=((1<<x[0])-1) | (x[1]<<m) | (((1<<x[2])-1)<<(m+1))
    if n<=26:
        # Enumerate all PRODUCT members for this independent literal check.
        X=[s for s in range(1<<m) if s.bit_count()>=p+r]
        Y=[s<<(m+1) for s in range(1<<v) if s.bit_count()<=t]
        nd=sum((literal&(a|b|z)).bit_count()<p or (literal|(a|b|z)).bit_count()>n-q
               for a in X for b in Y for z in (0,1<<m))
        assert nd==costs[x]
    print("single-insertion control: mask, orbit, deletions, resulting size",
          literal,x,costs[x],B+1-costs[x],flush=True)
    obj=dict(n=n,p=p,q=q,r=r,split=bench,prices=[[x,c] for x,c in costs.items()],
             zero_level=good,first_positive_level=first,zero_certificate=goodcert,
             first_positive_certificate=badcert,anchor_certificates=anchored,
             lower_bound_on_winner_deletions=nextcost)
    raw=json.dumps(obj,separators=(",",":")).encode()
    (out/f"{p}-{q}.json.gz").write_bytes(gzip.compress(raw,mtime=0))
    print("certificate SHA256",hashlib.sha256(raw).hexdigest(),
          "elapsed",round(time.monotonic()-start,2),flush=True)

for p,q,r,seconds in [(4,4,4,82),(8,10,3,50),(4,5,3,45),(12,15,3,40),
                       (2,2,4,30),(3,4,3,18)]:
    if time.monotonic()-start>263:
        break
    run(p,q,r,seconds)
```
