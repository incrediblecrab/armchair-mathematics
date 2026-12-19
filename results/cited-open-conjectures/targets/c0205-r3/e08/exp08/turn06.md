```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import numpy as np

V = range(18)
F, A = (1 << 18)-1, (1 << 9)-1
B = F ^ A
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

edge = []
for i in range(6):
    j = (i+1)%6
    edge.extend([{i,j}, {6+i,6+j}, {i,6+i}])
rows = tuple(sum(1<<j for j in V if i!=j and edge[i]&edge[j]) for i in V)
AB = [(u,v) for u in bits(A) for v in bits(rows[u]&B)]
BA = [(v,u) for u,v in AB]
bases = set()
for rem in combinations(AB,4):
    keep = set(AB)-set(rem)
    if len({u for u,v in keep})!=4 or len({v for u,v in keep})!=4:
        continue
    for rev in combinations(BA,4):
        for p in permutations(rev):
            C = list(rows)
            for (a,b),(c,d) in zip(rem,p):
                if a==d or c==b or C[a]>>d&1 or C[c]>>b&1:
                    break
                C[a]^=(1<<b)|(1<<d)
                C[c]^=(1<<d)|(1<<b)
            else:
                bases.add(tuple(C))
assert len(bases)==1237

def transform(C,flip,dual):
    p=[3*((v//3+3*dual)%6)+((1-v%3) if flip and v%3<2 else v%3) for v in V]
    R=[0]*18
    for u in V:
        for v in bits(C[u]):
            a,b=(p[v],p[u]) if dual else (p[u],p[v])
            R[a]|=1<<b
    return tuple(R)
def unions(rs):
    a=np.zeros(1<<len(rs),dtype=np.int32)
    for i,r in enumerate(rs):
        b=1<<i
        a[b:2*b]=a[:b]|r
    return a
def boundary(rs,u):
    return (unions(rs[:9])[u&A] | unions(rs[9:])[u>>9]) & ~u
pc=np.array([i.bit_count() for i in range(F+1)],dtype=np.uint8)
U=np.arange(F+1,dtype=np.int32)
fixed=tuple(r & (A if u<9 else B) for u,r in enumerate(rows))
U=U[(pc>=2)&(pc<=13)&(pc[boundary(fixed,U)]<=4)]

P=np.array(list(permutations(range(9))),dtype=np.uint8)
N=len(P)
ALL=(1<<N)-1
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(m):
    return np.unpackbits(np.frombuffer(m.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:N]
cell=[[pack(P[:,i]==j) for j in range(9)] for i in range(9)]
@lru_cache(maxsize=1280)
def rowhit(i,r):
    m=0
    for j in bits(r): m |= cell[i][j]
    return m
@lru_cache(maxsize=1280)
def avoid(l,r):
    if not l or not r: return ALL
    if l.bit_count()+r.bit_count()>9: return 0
    i=(l&-l).bit_length()-1
    return avoid(l^(1<<i),r)&~rowhit(i,r)
@lru_cache(None)
def forest(heavy):
    # Contract each added arc to its head; each old heavy arc now joins two heads.
    labels=np.tile(np.arange(9,dtype=np.uint8),(N,1))
    ok=np.ones(N,dtype=bool)
    ids=np.arange(N)
    for i,j in heavy:
        a=labels[ids,P[:,i]]
        b=labels[:,j].copy()
        ok &= a!=b
        labels=np.where(labels==a[:,None],b[:,None],labels)
    return pack(ok)

def rects(u,must,forbid):
    # Exact three-vertex separator, keeping the unique old crossing head if present.
    free=F^(u|must|forbid)
    for extra in combinations(bits(free),3-must.bit_count()):
        W=F^(u|must|sum(1<<v for v in extra))
        assert W.bit_count()>=2
        yield (u>>9,W&A)

st=Counter()
hist=Counter()
joint=Counter()
best=None
todo=set(bases)
while todo:
    C=min(todo)
    orb={transform(C,f,d) for f in range(2) for d in range(2)}
    assert orb<=todo
    todo-=orb
    w=len(orb)
    bd=boundary(C,U)
    ok=pc[bd]<=4
    us,bd=U[ok],bd[ok]
    zero=pc[bd]<=3
    L,R=us[zero],F^(bd[zero]|us[zero])
    E=[int(np.bitwise_or.reduce(R[((L>>u)&1)!=0],initial=0))&A for u in range(9,18)]
    pm=ALL
    for i,r in enumerate(E):
        pm &= rowhit(i,r)
    if not pm: continue
    st["eligible_bases"]+=w
    st["eligible_orbits"]+=1
    st["eligible_PM"]+=w*pm.bit_count()
    heavy=tuple((u-9,v) for u in range(9,18) for v in bits(C[u]&A))
    assert len(heavy)==4
    active=pm&forest(heavy)
    if not active: continue
    st["forest_bases"]+=w
    st["forest_PM"]+=w*active.bit_count()
    Z=set()
    for u,b in zip(map(int,L),map(int,bd[zero])):
        Z.update(rects(u,b,0))
    for l,r in Z:
        active &= ~avoid(l,r)
    if not active: continue
    st["strong_forest_bases"]+=w
    st["strong_forest_PM"]+=w*active.bit_count()
    new=[0]*9
    for l,r in Z:
        if not r or l.bit_count()+r.bit_count()>10: continue
        for i in bits(l):
            new[i] |= rowhit(i,r)&avoid(l^(1<<i),r)
    old=[]
    for i,y in heavy:
        x=i+9
        incoming=sum(1<<v for v in V if C[v]>>y&1)
        ix=((bd&(1<<y))!=0)&((us&incoming)==(1<<x))
        Z1=set()
        for u,b in zip(map(int,us[ix]),map(int,bd[ix])):
            Z1.update(rects(u,b^(1<<y),1<<y))
        crit=0
        for l,r in Z1:
            crit |= avoid(l,r)
        old.append(crit)
    a,b=active,active
    for m in new: a &= m
    for m in old: b &= m
    st["all_nine_added_critical"]+=w*a.bit_count()
    st["all_four_old_critical"]+=w*b.bit_count()
    st["minimal"]+=w*(a&b).bit_count()
    valid=unpack(active).astype(bool)
    nc=sum(unpack(m) for m in new)
    oc=sum(unpack(m) for m in old)
    for j,v in enumerate(np.bincount((5*nc+oc)[valid])):
        if v:
            joint[divmod(j,5)]+=w*int(v)
            hist[13-sum(divmod(j,5))]+=w*int(v)
    score=int((nc+oc)[valid].max())
    if best is None or score>best[0]:
        j=int(np.flatnonzero(valid&(nc+oc==score))[0])
        M=tuple((i+9,int(P[j,i])) for i in range(9))
        D=list(C)
        for u,v in M: D[u]|=1<<v
        best=(score,C,M,tuple(D),int(nc[j]),int(oc[j]))
assert (st["eligible_bases"],st["eligible_orbits"],st["eligible_PM"])==(364,101,74136960)
assert sum(hist.values())==st["strong_forest_PM"]
print("weighted prism counts",dict(st))
print("removable heavy arcs : strong forest completions",sorted(hist.items()))
print("(critical added,critical old) : strong forest completions",sorted(joint.items()))
print("best (critical/13,base rows,matching,completed rows,critical added,critical old)",best)
```
