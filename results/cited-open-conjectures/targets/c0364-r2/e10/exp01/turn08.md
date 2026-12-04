```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start=monotonic()
P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inside=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges,R=[],[]
for k,(i,j) in enumerate(P):
    S=[ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=S[a],S[a-1],S[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]]=1,-1
            R.append(row)
            edges.append((k,q))
R=np.array(R)
D=R[:,inside]
ei={frozenset((P[i],P[j])):k for k,(i,j) in enumerate(edges)}
def edge(p,q): return ei[frozenset((p,q))]
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

# Enumerate puzzles as CCW triangles 000,111,012,120,201, joining
# the two triangles across each edge labelled 2 to form a rhombus.
tiles=((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@lru_cache(None)
def strips(j,b):
    n=len(b)
    ans=[]
    def walk(i,l0,top,last,mask):
        for bot,d,l in tiles:
            if bot!=b[i]: continue
            if i==0:
                if l==2: continue
                ext=()
                left=l
            else:
                ext=next(((t,) for a,t,c in tiles if a==l and c==last),None)
                if ext is None: continue
                left=l0
            m=mask
            if bot==2: m |= 1<<edge((i,j),(i+1,j))
            if l==2: m |= 1<<edge((i,j),(i,j+1))
            if d==2:
                if i==n-1: continue
                m |= 1<<edge((i+1,j),(i,j+1))
            if i==n-1: ans.append((top+ext,left,d,m))
            else: walk(i+1,left,top+ext,d,m)
    walk(0,0,(),None,0)
    return ans
puzzles={}
def fill(bot,j,b,left,right,m):
    if not b:
        key=bot,right,left
        old=puzzles.get(key)
        puzzles[key]=(1,m) if old is None else (old[0]+1,old[1])
        return
    for top,l,r,dm in strips(j,b):
        assert not m&dm
        fill(bot,j+1,top,left|(l<<(7-j)),right|(r<<j),m|dm)
for bot in range(256):
    fill(bot,0,tuple((bot>>i)&1 for i in range(8)),0,0,0)
horn=[]
for b,(cnt,m) in puzzles.items():
    if cnt!=1 or not m: continue
    assert b[0].bit_count()==b[1].bit_count()==b[2].bit_count()
    w=np.zeros(45,dtype=np.int64)
    for s,bb in enumerate(b):
        for j in bits(bb):
            w[ix[rot((j,0),s)]]-=1
            w[ix[rot((j+1,0),s)]]+=1
    assert np.array_equal(R[list(bits(m))].sum(axis=0),w)
    horn.append(m)
assert len(horn)==8499
print("Unique nontrivial puzzles:",len(horn),"verified by 45-coordinate telescoping;",
      "all boundary triples:",len(puzzles),"seconds:",round(monotonic()-start,1),flush=True)

K=2
def lit(i,h): return 1+int(i)+(h-1)*84
def gap(i): return 169+i
cls=[[-lit(i,2),lit(i,1)] for i in range(84)]
for m in horn: cls.append([lit(i,1) for i in bits(m)])
for k in inside:
    i,j=P[k]
    sp=[edge((i,j),(i+x,j+y)) for x,y in dirs]
    for a,b,c,d in ((0,5,2,3),(2,1,4,5),(4,3,0,1)):
        z=tuple(sp[x] for x in (a,b,c,d))
        assert np.array_equal(R[z[0]]+R[z[1]],R[z[2]]+R[z[3]])
        for a,b,c,d in (z,(z[2],z[3],z[0],z[1])):
            for x,y in product(range(3),repeat=2):
                lo=([-lit(a,x)] if x else [])+([-lit(b,y)] if y else [])
                for t in range(max(1,x+y-1),min(2,x+y)+1):
                    cls.append(lo+[lit(c,t),lit(d,x+y+1-t)])
for s,j in product(range(3),range(1,8)):
    k=ix[rot((j,0),s)]
    a,b=[lit(i,1) for i,e in enumerate(edges) if k in e]
    f=gap(s*7+j-1)
    cls.extend(([-f,a,b],[-a,f],[-b,f]))
sol=Solver(name="g4",bootstrap_with=cls)
top=189
installed=set()
prev=None
def move(z):
    global top,prev
    key=tuple(map(int,z))
    if key in installed: return False
    dem=-(D@np.array(key))
    assert 0<dem.max()<=2 and any(key)
    installed.add(key)
    req=[lit(i,int(dem[i])) for i in np.flatnonzero(dem>0)]
    f,a,b=top+1,top+2,top+3
    top+=3
    sol.add_clause([f]+[-l for l in req])
    sol.add_clause([-f,a])
    if prev:
        x,y=prev
        for c in ([-x,a],[-y,b],[-x,-f,b],[-y,-f]): sol.add_clause(c)
    prev=(a,b)
    return True

adj=[]
for k in inside:
    i,j=P[k]
    adj.append(sum(1<<l for l,t in enumerate(inside) if
                   (P[t][0]-i,P[t][1]-j) in dirs))
patches={1<<i for i in range(21)}
for size in range(1,5):
    nxt=set()
    for m in sorted(patches):
        z=np.array([(m>>i)&1 for i in range(21)])
        move(z); move(-z)
        nb=0
        for i in bits(m): nb|=adj[i]
        nxt.update(m|(1<<i) for i in bits(nb&~m))
    patches=nxt

# Exact separation oracle for three distinct nonzero moves in {-1,0,1}^21.
# It is only a source of valid cuts: finding fewer than three proves nothing.
mc=[]
def ge0(i): return 169+int(i)
def ge1(i): return 190+int(i)
for i in range(21): mc.append([-ge1(i),ge0(i)])
mc.append([l for i in range(21) for l in (-ge0(i),ge1(i))])
def forbid(i,v):
    return [ge0(i)] if v==-1 else [-ge1(i)] if v==1 else [-ge0(i),ge1(i)]
for j,row in enumerate(D):
    ids=np.flatnonzero(row)
    for vals in product((-1,0,1),repeat=len(ids)):
        h=-sum(int(row[i])*v for i,v in zip(ids,vals))
        if h<=0: continue
        c=[l for i,v in zip(ids,vals) for l in forbid(i,v)]
        mc.append(c+([lit(j,h)] if h<=2 else []))
ms=Solver(name="g4",bootstrap_with=mc)
mtop=210
def separate(s):
    global mtop
    mtop+=1
    sel=mtop
    ass=[sel]+[lit(i,k) if s[i]>=k else -lit(i,k) for k in (1,2) for i in range(84)]
    zs=[]
    try:
        for _ in range(8):
            if not ms.solve(assumptions=ass): break
            md=ms.get_model()
            z=tuple(int(md[ge0(i)-1]>0)+int(md[ge1(i)-1]>0)-1 for i in range(21))
            assert any(z) and np.all(s+D@np.array(z)>=0)
            zs.append(z)
            ms.add_clause([-sel]+[l for i,v in enumerate(z) for l in forbid(i,v)])
    finally:
        ms.add_clause([-sel])
    return zs

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def cost(m):
    b=[0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
def cat(p): return p[0]|(p[1]<<7)|(p[2]<<14)
def orbit(m):
    p=tuple((m>>(7*i))&127 for i in range(3))
    return {cat(q) for b in (p,tuple(rev[x] for x in p)) for q in permutations(b)}
pats=[(21-sum(C[x] for x in p),cat(p)) for p in combinations_with_replacement(range(128),3)
      if p<=tuple(sorted(rev[x] for x in p)) and sum(C[x] for x in p)<=17]
pats.sort(reverse=True)
allm=np.array([p for d,p in pats],dtype=np.int32)
dims=np.array([d for d,p in pats])
covered=np.zeros(len(pats),dtype=bool)
cores=[]
stats=Counter()
last=None
for no,(d,m) in enumerate(pats):
    if monotonic()-start>247: break
    if covered[no]: continue
    last=(d,tuple((m>>(7*i))&127 for i in range(3)))
    ass=[gap(i) for i in bits(m)]
    for it in range(32):
        sol.conf_budget(1800)
        res=sol.solve_limited(assumptions=ass)
        if res is None:
            stats["SAT budget"]+=1
            break
        if not res:
            core=sol.get_core() or []
            # An UNSAT core imposes only positive gaps, never zero gaps.
            # Thus it excludes every superpattern, also in LR-equivalent orientations.
            cm=sum(1<<(l-169) for l in core)
            assert not cm&~m
            cores.append(cm)
            for x in orbit(cm):
                covered|=(allm&x)==x
                sol.add_clause([-gap(i) for i in bits(x)])
            stats["positive-gap cores"]+=1
            break
        md=sol.get_model()
        s=(np.array(md[:84])>0).astype(np.int64)+(np.array(md[84:168])>0)
        zs=separate(s)
        if len(zs)<3:
            stats["ternary relaxation survives"]+=1
            break
        assert sum(move(z) for z in zs)>0
        stats["move refinements"]+=1
    else: stats["iteration budget"]+=1
    if sum(stats[k] for k in ("positive-gap cores","SAT budget","ternary relaxation survives","iteration budget"))%100==0:
        print("progress",last,"covered",int(covered.sum()),"moves",len(installed),
              dict(stats),"seconds",round(monotonic()-start,1),flush=True)
print("Coverage by nominal dimension (certified / total):",
      [(d,int(covered[dims==d].sum()),int((dims==d).sum())) for d in sorted(set(dims))],
      "last visited",last,"stats",dict(stats),"global moves",len(installed),
      "core sizes",dict(Counter(m.bit_count() for m in cores)),"seconds",round(monotonic()-start,1),flush=True)
sol.delete()
ms.delete()
```
