```python
from itertools import product, combinations
from functools import reduce
from collections import Counter
import numpy as np

def four(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1)
            for b in range(n-a+1) for c in range(n-a-b+1)]

def grid(t):
    return [a+b+c for j in range(t+1) for b in four(j)
            for a in four(t-j) for c in four(t-j)]

def forms(y,S):
    x=[[0]*6 for _ in range(6)]
    for h,(i,j) in enumerate((i,j) for p,r in ((0,2),(0,4),(2,4))
                             for i in (p,p+1) for j in (r,r+1)):
        x[i][j]=y[h]
    out=[]
    for h,k in enumerate((1,3,5)):
        x[k-1][k]=S[h]-sum(x[i][j] for i in range(k) for j in range(k,6))
        out.append([-x[k-1][k]])
    for i in range(5):
        out.append([sum(x[k][i+1] for k in range(h+1))-sum(x[k][i] for k in range(h))
                    for h in range(i+1)])
        out.append([sum(x[i][j:])-sum(x[i+1][j+1:]) for j in range(i+1,6)])
    return out

Z=(0,)*12
S0=(0,)*3
owners=[]
slopes=[]
base=forms(Z,S0)
der=[forms(Z,tuple(int(i==h) for i in range(3))) for h in range(3)]
for j,v in enumerate(base):
    own,=[h for h in range(3) if any(der[h][j])]
    owners.append(own)
    slopes.append(der[own][j])
print("owners of the 3 positivity and 10 gap groups:", owners,flush=True)

def join(out,key,q,H):
    # For paths with the same scale-one mask: exact UNION of scale-two arrays,
    # and INTERSECTION of the lists of known halfspaces (a real relaxation).
    if key in out:
        r,K=out[key]
        out[key]=(r|q,K&H)
    else:
        out[key]=(q,H)

def combine(A,B):
    C={}
    for p,(q,H) in A.items():
        for a,(b,K) in B.items():
            z=p&a
            if z.bit_count()>=3:
                join(C,z,q&b,H|K)
    return C

def run(t):
    v=grid(1)
    g1,g2=grid(t),grid(2*t)
    def values(gridpoints):
        return np.array([sum(forms(y,S0),[]) for y in gridpoints],dtype=np.int16).T
    V,W1,W2=map(values,(v,g1,g2))
    def mask(b):
        return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
    p0,q0=(1<<len(g1))-1,(1<<len(g2))-1
    identity={p0:(q0,0)}
    buckets={}
    hp=[]
    offset=0
    look=[]
    for line,w1,w2 in zip(V,W1,W2):
        lo,hi=int(min(line)),int(max(line))
        typ=tuple(int(x)-lo for x in line)
        if typ not in buckets:
            buckets[typ]=offset
            hp.extend((typ,k) for k in range(t*(hi-lo)))
            offset+=t*(hi-lo)
        b=buckets[typ]
        ll,hh=t*lo,t*hi
        look.append((ll,hh,[(mask(w1<=k),mask(w2<=2*k),
                              ((1<<(hh-k))-1)<<(b+k-ll))
                             for k in range(ll,hh)]))
    rows=[]
    i=0
    for v0 in base:
        rows.append(list(range(i,i+len(v0))))
        i+=len(v0)
    def single(i,k):
        lo,hi,table=look[i]
        if k<lo: return (0,0,0)
        if k>=hi: return (p0,q0,0)
        return table[k-lo]
    # D bounds the absolute contribution of crossing variables on the
    # whole real base polytope. For S>2D, a +S term dominates every
    # slope-zero term; -S terms are vacuous against any nonnegative gap.
    D=t*int(abs(V).max())
    cap=2*D+1
    local=[]
    for h in range(3):
        opts={}
        for S in range(cap+1):
            partial=identity
            for j in range(len(base)):
                if owners[j]!=h: continue
                choices={}
                for gap in (range(1) if j<3 else range(D+S+1)):
                    p,q,H=p0,q0,0
                    for i,c in zip(rows[j],slopes[j]):
                        a,b,K=single(i,gap-c*S)
                        p&=a; q&=b; H|=K
                    if p.bit_count()>=3: join(choices,p,q,H)
                partial=combine(partial,choices)
            for p,(q,H) in partial.items():
                join(opts,p,q,H)
        local.append(opts)
    # Dropping nu-order constraints only enlarges the search: no genuine
    # LR parameter choice is omitted.
    print("cuts",t,"S cap",cap,"local mask counts",list(map(len,local)),flush=True)
    combos=combine(local[0],local[2])
    print("end-pair combinations",len(combos),"middle",len(local[1]),flush=True)
    final={}
    for p,(q,H) in combos.items():
        for a,(b,K) in local[1].items():
            z=p&a
            if z.bit_count()==3:
                join(final,z,q&b,H|K)
    sums2=Counter()
    support=Counter()
    index2={y:i for i,y in enumerate(g2)}
    for mask1,(q,H) in final.items():
        I=[g1[i] for i in range(len(g1)) if mask1>>i&1]
        mink=0
        for x in I:
            for y in I:
                mink|=1<<index2[tuple(a+b for a,b in zip(x,y))]
        assert (q&mink)==mink
        sums2[mink.bit_count(),(q&~mink).bit_count()]+=1
        # A halfspace whose RHS equals its minimum on all remaining
        # corners forces equality, deleting every corner above its RHS.
        live=list(range(20))
        cuts=[(typ,k) for i,(typ,k) in enumerate(hp) if H>>i&1]
        while True:
            prev=len(live)
            for typ,k in cuts:
                if all(t*typ[i]>=k for i in live):
                    live=[i for i in live if t*typ[i]==k]
            if len(live)==prev: break
        support[len(live)]+=1
    print("cuts",t,"all distinct three-array sets",len(final),
          "(#pair sums,#additional possible F2 arrays):",dict(sorted(sums2.items())),
          "remaining base corners in common real relaxation:",dict(sorted(support.items())),
          flush=True)

run(1)
run(2)
```
