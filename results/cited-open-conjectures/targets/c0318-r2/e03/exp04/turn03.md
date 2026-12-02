```python
from itertools import combinations
from functools import cache
from math import comb
from time import monotonic

m = 10
D = [(a,b) for a,b in combinations(range(m),2) if 1 < b-a < m-1]
bit = {p:1<<i for i,p in enumerate(D)}
ear = bit[0,2]

def cross(p,q):
    a,b=p; c,d=q
    return a<c<b<d or c<a<d<b

def bits(A):
    while A:
        b=A&-A
        yield b.bit_length()-1
        A-=b

def unpack(P):
    return tuple(D[i] for i in bits(P))

@cache
def triang(a,b):
    if b-a<=2:
        return (0,)
    return tuple(s|t|bit.get((a,j),0)|bit.get((j,b),0)
                 for j in range(a+1,b) for s in triang(a,j) for t in triang(j,b))

def profiles(r):
    # The unique old face against (9,0) has r vertices. Every other
    # old face is a triangle, since no new vertex can see inside it.
    out=[]
    for mid in combinations(range(1,9),r-2):
        root=(0,*mid,9)
        vals=[0]
        for a,b in zip(root,root[1:]):
            vals=[s|t|bit.get((a,b),0) for s in vals for t in triang(a,b)]
        out.extend(vals)
    assert len(set(out))==len(out) and all(t.bit_count()==10-r for t in out)
    return out

packets=[sum(bit[p] for p in P) for h in (2,3) for P in combinations(D,h)
         if all(not cross(p,q) for p,q in combinations(P,2))]
assert len(packets)==2310

def cat(j):
    return comb(2*j,j)//(j+1)

def layer(r):
    A=profiles(r)
    S=[t for t in A if t&ear]
    X=[t for t in A if not t&ear]
    sf=(1<<len(S))-1; xf=(1<<len(X))-1
    def cols(T):
        return [sum(1<<j for j,t in enumerate(T) if t&(1<<i)) for i in range(len(D))]
    sx=cols(S); xx=cols(X)
    rows=[]
    for P in packets:
        x=xf; hit=0
        for i in bits(P):
            x &= xx[i]
            hit |= sx[i]
        if x:
            rows.append((x.bit_count(),P,x,sf^hit))
    rows.sort(reverse=True)
    xc=[z[0] for z in rows]; ps=[z[1] for z in rows]
    ext=[z[2] for z in rows]; loss=[z[3] for z in rows]
    N=len(rows)
    incidence=[sum(1<<j for j,P in enumerate(ps) if P&(1<<i)) for i in range(len(D))]
    adj=[]
    for j,P in enumerate(ps):
        h=0
        for i in bits(P):
            h |= incidence[i]
        adj.append(h & ~((1<<(j+1))-1))
    steps=0
    deadline=monotonic()+26
    class Limit(Exception): pass
    class Positive(Exception): pass
    witness=None
    def dfs(cand,x,y,depth,path):
        nonlocal steps,witness
        a=x.bit_count(); b=y.bit_count()
        while cand:
            v=cand&-cand; i=v.bit_length()-1; cand-=v
            if a+(4-depth)*xc[i]<=b:
                break
            steps+=1
            if steps%16384==0 and monotonic()>deadline:
                raise Limit
            x1=x|ext[i]; y1=y|loss[i]
            a1=x1.bit_count(); b1=y1.bit_count()
            if a1>b1:
                witness=(a1,b1,[unpack(ps[j]) for j in (*path,i)])
                raise Positive
            rem=3-depth
            if rem and a1+rem*xc[i]>b1:
                more=cand&adj[i]
                if more and a1+rem*xc[(more&-more).bit_length()-1]>b1:
                    dfs(more,x1,y1,depth+1,(*path,i))
    status="all gains <= 0 (even allowing a common chord)"
    try:
        dfs((1<<N)-1,0,0,0,())
    except Positive:
        status=("positive profile-layer gain, not an inflated-polygon certificate",witness)
    except Limit:
        status="time cap: unresolved"
    print("r, profiles, star profiles, active packets, nodes, result:",
          r,len(A),len(S),N,steps,status,flush=True)
    return len(A)

counts={r:layer(r) for r in range(3,11)}
# For a root face with r old vertices its positive multiplicity is w_r(k).
# Removing the inflated boundary leaves one and only one of these profiles.
# Verify the triangular Catalan change of basis at several inflation sizes.
for k in (3,4,10,100):
    w={}
    for h in range(3,11):
        def B(r):
            d=r-1; u=h-1
            return comb(2*u-d,u)*d//(2*u-d)
        w[h]=cat(k+h-2)-sum(B(r)*w[r] for r in range(3,h))
        assert w[h]>0
    assert sum(counts[r]*w[r] for r in counts)==cat(k+8)
    if k==3:
        print("root-face multiplicities for k=3:",list(w.values()))
```
