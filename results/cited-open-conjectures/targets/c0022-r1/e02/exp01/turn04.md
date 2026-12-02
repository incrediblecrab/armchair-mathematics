```python
# Both d-1 winners so far came from Golay codes. Test every pure
# shortening, not just one coordinate set per size up to five deletions.
# A mask denotes KEPT coordinates, with the extension coordinate last.
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

def golay(q, a):
    n = 23 if q == 2 else 11
    H = np.zeros(((n+1)//2, n+1), dtype=np.int16)
    for j in range(len(H)):
        H[j,j:j+len(a)] = a
    H[:,-1] = -H[:,:-1].sum(axis=1) % q
    assert not np.any(H @ H.T % q)
    powers = q**np.arange(len(H),dtype=np.int32)
    digits = np.arange(q**len(H))[:,None]//powers % q
    wt = Counter(np.count_nonzero(digits@H % q,axis=1).tolist())
    assert wt == ({0:1,8:759,12:2576,16:759,24:1} if q==2
                  else {0:1,6:264,9:440,12:24})
    # Explicit ambient translations by each nonzero column multiple.
    trans = np.stack([((digits+m*col)%q)@powers for col in H.T
                      for m in range(1,q)]).astype(np.int16)
    return H,trans

def coordinate_group(H,q):
    # Use only verified permutations. The smaller cyclic group is enough
    # to exhaust the ternary case without any monomial-group assumption.
    n=H.shape[1]-1
    generators=[tuple((i+1)%n for i in range(n))+(n,)]
    if q==2:
        generators.append(tuple(n if i==0 else -pow(i,-1,n)%n
                                for i in range(n))+(0,))
    for g in generators:
        assert sorted(g)==list(range(n+1)) and not np.any(H[:,g]@H.T%q)
    start=tuple(range(n+1)); group=[start]; seen={start}
    for v in group:
        for g in generators:
            w=tuple(g[j] for j in v)
            if w not in seen:
                seen.add(w); group.append(w)
    assert len(group)==(6072 if q==2 else 11)
    return np.left_shift(np.uint32(1),np.array(group,dtype=np.uint32)).T.copy()

def shortened_array(mask,n,q,trans):
    K=[j for j in range(n) if mask>>j&1]
    if len(K)<5: return "small",None
    # When the retained columns lose rank, the shortened coset graph
    # is the component of zero, not all of the original syndrome space.
    T=trans[[j*(q-1)+m for j in K for m in range(q-1)]]
    N=T.shape[1]
    frontier=np.array([0],dtype=np.int16)
    dist=np.full(N,-1,dtype=np.int8); dist[0]=0
    d=0
    while True:
        targets=T[:,frontier].ravel()
        fresh=targets[dist[targets]<0]
        if not len(fresh): break
        d+=1
        dist[fresh]=d
        frontier=np.flatnonzero(dist==d)
    if d<5: return "small",None
    b=[]; c=[]
    for j in range(d+1):
        nb=dist[T[:,dist==j]]
        inward=(nb==j-1).sum(axis=0); outward=(nb==j+1).sum(axis=0)
        if inward.min()!=inward.max() or outward.min()!=outward.max():
            return "unequal",None
        if j: c.append(int(inward[0]))
        if j<d: b.append(int(outward[0]))
    return "DR",(tuple(b),tuple(c))

parents={}
for q,a in [(2,[1,1,0,0,0,1,1,1,0,1,0,1]),(3,[2,2,1,2,0,1])]:
    H,T=golay(q,a); bits=coordinate_group(H,q); n=len(bits)
    reps={0}; total=Counter(); weighted=Counter(); dr=Counter()
    for size in range(n+1):
        nxt=set(); mass=0
        for mask in sorted(reps):
            kept=[j for j in range(n) if mask>>j&1]
            images=(np.bitwise_or.reduce(bits[kept],axis=0) if kept
                    else np.zeros(bits.shape[1],dtype=np.uint32))
            assert int(images.min())==mask
            orbit=len(np.unique(images)); mass+=orbit
            status,ia=shortened_array(mask,n,q,T)
            total[status]+=1; weighted[status]+=orbit
            if ia:
                parents.setdefault(ia,(q,hex(mask)))
                dr[ia]+=orbit
            for j in range(n):
                if not (mask>>j&1):
                    nxt.add(int(np.min(images|bits[j])))
        assert mass==comb(n,size),(q,size,mass)
        reps=nxt
    assert sum(weighted.values())==2**n
    print("GOLAY",q,"orbit counts",dict(total),"coordinate-set counts",dict(weighted))
    for ia,num in dr.items():
        print("  DR",ia,"number of kept sets",num,"example",parents[ia])

def fusion_scan(ia):
    bb,cc=ia; d=len(bb); b=bb+(0,); c=(0,)+cc
    a=[b[0]-b[j]-c[j] for j in range(d+1)]
    T=np.diag(a).astype(object)+np.diag(bb,1)+np.diag(cc,-1)
    M=[np.eye(d+1,dtype=object),T]
    for j in range(1,d):
        Z=T@M[j]-a[j]*M[j]-b[j-1]*M[j-1]
        assert not np.any(Z%c[j+1]); M.append(Z//c[j+1])
    assert np.all(T@M[-1]==a[-1]*M[-1]+b[-2]*M[-2])
    assert all(np.all(Z>=0) for Z in M) and np.all(sum(M)==sum(M)[0,:])
    for r in range(1,(d if d<=12 else 2)+1):
        for S in combinations(range(1,d+1),r):
            B=sum(M[s] for s in S)
            L=[[0]]; unseen=set(range(1,d+1))
            while True:
                w=B[:,L[-1]].sum(axis=1)
                new=sorted(t for t in unseen if w[t])
                if not new: break
                L.append(new); unseen.difference_update(new)
            if unseen: yield S,"disconnected",None; continue
            if len(L)<6: yield S,"small",None; continue
            cnt=np.stack([B[:,v].sum(axis=1) for v in L],axis=1)
            if any(np.any(cnt[v]!=cnt[v[0]]) for v in L):
                yield S,"unequal",None; continue
            Q=cnt[[v[0] for v in L]]
            new=(tuple(map(int,np.diag(Q,1))),tuple(map(int,np.diag(Q,-1))))
            if S==(1,): assert ia==new
            yield S,"DR",new

out=defaultdict(list); totals=Counter()
for ia,origin in parents.items():
    for S,status,new in fusion_scan(ia):
        totals[status]+=1
        if new: out[new].append((origin,S))
print("FUSIONS",len(parents),"distinct parent arrays",dict(totals),"distinct outputs",len(out))

x=sp.Symbol("x")
def exact(ia):
    bb,cc=ia; d=len(bb); b=bb+(0,); c=(0,)+cc; k=b[0]
    a=[k-b[j]-c[j] for j in range(d+1)]
    p,Q=1,x-a[0]
    for t in range(1,d+1): p,Q=Q,sp.expand((x-a[t])*Q-b[t-1]*c[t]*p)
    roots=[]
    for f,m in sp.factor_list(Q)[1]:
        assert m==1
        roots.extend((I,f) for I,e in sp.Poly(f,x).intervals(eps=sp.Rational(1,10**40)))
    roots.sort(key=lambda t:t[0])
    assert len(roots)==d+1 and roots[-1][0]==(k,k)
    assert all(roots[j][0][1]<roots[j+1][0][0] for j in range(d))
    (l,r),f=roots[-2]
    def rem(z): return sp.rem(z,f,x,domain=sp.QQ)
    u=[sp.Integer(1),rem(x/k)]
    for j in range(1,d): u.append(rem(((x-a[j])*u[-1]-c[j]*u[-2])/b[j]))
    assert rem((x-a[d])*u[-1]-c[d]*u[-2])==0
    def D(i,j): return rem(i*i*(1-u[j])-j*j*(1-u[i]))
    def box(z):
        low=high=0
        for v in sp.Poly(z,x).all_coeffs():
            vals=(l*low,r*low,l*high,r*high)
            low=min(vals)+v; high=max(vals)+v
        return low,high
    def sgn(z):
        if z==0:return 0
        lo,hi=box(z); assert lo>0 or hi<0
        return 1 if lo>0 else -1
    rows=[]
    for i in range(d//2+1,d-1):
        g,h=D(i,d-1),D(i,d)
        margin=g if sgn(g-h)<=0 else h
        rows.append((i,g,h,sgn(g),sgn(h),box(margin)))
    return (l,r),f,rows,sgn(D(d-1,d))

ranking=[]
for ia,orig in out.items():
    I,f,rows,en=exact(ia)
    print("SCORED",ia,"first origin",orig[0],"origins",len(orig),
          "theta1 factor",f,"interval",I,"endpoint sign",en,
          "interior signs",[(i,s,t) for i,g,h,s,t,box in rows])
    for i,g,h,s,t,box in rows:
        rec=(ia,orig[0],I,f,i,g,h)
        ranking.append((box,rec))
        if s>0 and t>0: print("HIT",rec)
best=max(box[0] for box,rec in ranking)
for box,rec in ranking:
    if box[1]>=best: print("CLOSEST",rec,"margin enclosure",box)
```
