```python
import itertools as it
from collections import Counter
import numpy as np

def vec(d):
    return (np.arange(3**d)[:,None] // (3**np.arange(d)) % 3).astype(np.int16)

# Fix two distinct marked points in one quotient fiber. Swapping them
# translates the entire layer of completions by their difference delta.
# Both copies must fit in the same hole set. This constrains every
# within-fiber difference at once, not just the cardinality of one layer.
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
sz=occ.sum(1)
cores={30:(0,41),31:(0,122),32:(0,125),35:(4,22),38:(4,40)}
V=vec(5); Q=len(V); pw=3**np.arange(5)
add=((V[:,None,:]+V[None,:,:])%3) @ pw
neg=((-V)%3) @ pw
hole={}; overlaps={}
for i,E in cores.items():
    U=tuple(pw)+(0,)+E
    sums=((occ @ V[list(U)])%3) @ pw
    h=(np.bincount(sz*Q+sums,minlength=17*Q).reshape(17,Q)==0)
    hole[i]=h
    overlaps[i]=np.array([(row[None,:] & row[add]).sum(1) for row in h])
    print("core",i,"hole sizes",h.sum(1).tolist(),flush=True)

v=vec(2); wt=3**np.arange(2)
perms=[]
for e in it.product(range(3),repeat=4):
    p=((v @ np.array(e).reshape(2,2))%3) @ wt
    if len(set(p.tolist()))==9:
        perms.append(p)

def lower(m,z):
    return np.where((z>0)&(z<m),np.maximum(z+1,m-z+1),1).max(axis=-1)

# Is there a cap of target size in the Cayley graph? Normalize the first
# point to zero. A node limit only changes "unknown" into "not pruned".
def fits(D,target,limit=12000):
    if target<=1: return True
    D=D.copy(); D[0]=False
    xs=np.flatnonzero(D)
    if len(xs)+1<target: return False
    if len(xs)>120: return True
    nodes=0
    def rec(S,P,k):
        nonlocal nodes
        nodes+=1
        if nodes>=limit or k==0: return True
        while len(P)>=k:
            x=P[0]; P=P[1:]
            R=P[D[add[neg[x],P]]]
            if len(R)<k-1: continue
            R=R[~np.isin(R,neg[add[x,S]])]
            if rec(S+[x],R,k-1): return True
        return False
    return rec([0],xs,target-1)

seen=set(); passed=Counter(); surviving=Counter(); small=Counter()
records=[]
for cut in it.combinations(range(22),8):
    m=tuple(b-a-1 for a,b in zip((-1,)+cut,cut+(22,)))
    if m in seen: continue
    ma=np.array(m)
    if np.any((ma @ v)%3): continue
    seen.update(tuple(ma[p]) for p in perms)
    idx=np.flatnonzero(ma); mt=ma[idx]
    z=np.array(list(it.product(*(range(n+1) for n in mt))),dtype=np.int16)
    z=z[(z.sum(1)<=7)&np.all((z @ v[idx])%3==0,axis=1)]
    layers=15-z.sum(1)
    req=np.zeros(17,dtype=int)
    np.maximum.at(req,layers,lower(mt,z))
    for i,h in hole.items():
        if np.any(req>h.sum(1)): continue
        passed[i]+=1
        dirs=[]
        for j,n in enumerate(mt):
            if n==1:
                dirs.append(242); continue
            use=(z[:,j]>0)&(z[:,j]<n)
            z1=z[use].copy(); m1=mt.copy()
            z1[:,j]-=1; m1[j]-=2
            rr=np.zeros(17,dtype=int)
            np.maximum.at(rr,layers[use],lower(m1,z1))
            D=(overlaps[i]>=rr[:,None]).all(0)
            D[0]=False
            dirs.append(int(D.sum()))
            if not fits(D,int(n)): break
        else:
            surviving[i]+=1
            small[i,min(dirs)]+=1
            records.append((i,m,dirs))
print("cardinality pass",sorted(passed.items()),"swap/cap pass",sorted(surviving.items()))
print("minimum allowed nonzero direction counts",sorted(small.items()))
for i in cores:
    print("sample survivors",i,[r for r in records if r[0]==i][:3])

# Independent exact test of the four-pair contraction: use two copies
# of each matched edge of U, choosing one endpoint from each copy.
# Centered eight-term sums contain the entire direction space of these
# edges. Hence W must fail to split equally in EVERY contracted quotient.
def match(xs):
    if not xs: yield (); return
    for j in range(1,len(xs)):
        for t in match(xs[1:j]+xs[j+1:]):
            yield ((xs[0],xs[j]),)+t
for d,E in [(5,e) for e in cores.values()]+[(6,(x,)) for x in (0,4,13,41,80,121,368)]+[(7,())]:
    Vd=vec(d); p=3**np.arange(d); U=Vd[list(tuple(p)+(0,)+E)]
    mid=((occ[sz==8] @ U)%3) @ p
    ctr=U.sum(0)%3
    spaces=set(); union=set()
    coef=np.array(list(it.product(range(3),repeat=4)))
    for M in match(tuple(range(8))):
        edges=np.array([U[a]-U[b] for a,b in M])
        H=frozenset((((coef @ edges)%3) @ p).tolist())
        spaces.add(H)
        union.update((((coef @ edges+ctr)%3) @ p).tolist())
    assert union==set(mid.tolist())
    print("d,extra",d,E,"distinct contraction spaces by size",
          sorted(Counter(map(len,spaces)).items()),"exact central layer",len(union))
```
