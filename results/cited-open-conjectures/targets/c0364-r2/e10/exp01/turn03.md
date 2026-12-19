```python
from pathlib import Path
import sys
sys.path.insert(0, str(Path.cwd()))

src = r'''
import numpy as np
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache

P=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(P)}
inside=[k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges=[]
R=[]
for k,(i,j) in enumerate(P):
    star=[ix.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v=star[a],star[a-1],star[a+1]
        if None not in (q,u,v):
            row=np.zeros(45,dtype=np.int64)
            row[[k,q]]=1
            row[[u,v]]=-1
            edges.append((k,q))
            R.append(row)
R=np.array(R)
D=R[:,inside]
assert D.shape==(84,21)
ei={frozenset(e):k for k,e in enumerate(edges)}
def rot(p,s):
    i,j=p
    for _ in range(s): i,j=8-i-j,i
    return i,j
stars=[]
for k in inside:
    i,j=P[k]
    sp=[ei[frozenset((k,ix[i+x,j+y]))] for x,y in dirs]
    # Check that the lengths really do balance in these six directions.
    assert not np.any(np.array(dirs).T@R[sp])
    cs=[sum(1<<sp[i] for i in c) for c in
        ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]
    stars.append((sum(1<<t for t in sp),cs))
walls=[]
for s in range(3):
    w=[]
    for j in range(1,8):
        k=ix[rot((j,0),s)]
        es=[l for l,e in enumerate(edges) if k in e]
        assert len(es)==2
        expected=np.zeros(45,dtype=int)
        expected[k]=2
        expected[[ix[rot((j-1,0),s)],ix[rot((j+1,0),s)]]]=-1
        assert np.array_equal(R[es].sum(axis=0),expected)
        w.append(sum(1<<l for l in es))
    walls.append(w)
absent=[[sum(t for j,t in enumerate(w) if not m>>j&1) for m in range(128)]
        for w in walls]
ALL=(1<<84)-1
def cost(m):
    b=[0]+[j for j in range(1,8) if m>>(j-1)&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C=list(map(cost,range(128)))
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def patterns(d):
    for p in combinations_with_replacement(range(128),3):
        if sum(C[i] for i in p)==21-d and p<=tuple(sorted(rev[i] for i in p)):
            yield p
def orientations(p):
    return [p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]
@lru_cache(None)
def close(q):
    u=ALL^(absent[0][q[0]]|absent[1][q[1]]|absent[2][q[2]])
    while True:
        old=u
        for star,cs in stars:
            v=u&star
            if not v or v==star: continue
            t=0
            for c in cs:
                if c&v==c: t|=c
            u^=v^t
        if u==old: break
    if any(not (u&t) for s,m in enumerate(q) for j,t in enumerate(walls[s]) if m>>j&1):
        return -1
    return u
@lru_cache(maxsize=16384)
def basis(u):
    rows=[i for i in range(84) if not u>>i&1]
    E=D[rows].copy()
    B=np.eye(21,dtype=np.int64)
    while E.size and np.any(E):
        rr,cc=np.where(abs(E)==1)
        if not len(rr): return None
        i,j=int(rr[0]),int(cc[0])
        r=E[i]*E[i,j]
        keep=np.arange(E.shape[1])!=j
        B=B[:,keep]-B[:,j,None]*r[None,keep]
        E=E[:,keep]-E[:,j,None]*r[None,keep]
        assert max(abs(E).max(initial=0),abs(B).max(initial=0))<10000
    A=D@B
    assert not np.any(A[rows])
    return A,B
def signed(A):
    return tuple(sorted({tuple(map(int,r)) for r in A if np.any(r)}))
@lru_cache(None)
def interior_moves(N):
    d=len(N[0])
    V=np.array(list(product(range(-3,4),repeat=d)),dtype=np.int64)
    V=V[(V!=0).any(axis=1)]
    ok=V[(V@np.array(N).T>=-1).all(axis=1)]
    return len(ok)
'''
path=Path("ktt8_rank8_exact_v3.py")
if not path.exists():
    with path.open("x") as f: f.write(src)
assert path.read_text()==src
import ktt8_rank8_exact_v3 as h
from collections import Counter
import time

print("Earlier modules available in cwd:", [p.name for p in Path.cwd().glob("ktt8_four_hive*.py")],flush=True)
for d in (4,2):
    start=time.monotonic()
    stats=Counter()
    dims=Counter()
    samples={}
    normalsets=set()
    for p in h.patterns(d):
        stats["selected by block cost"]+=1
        qs=h.orientations(p)
        us=[h.close(q) for q in qs]
        if -1 in us:
            stats["impossible positive gap"]+=1
            continue
        choices=[(q,u,h.basis(u)) for q,u in zip(qs,us)]
        if any(ab is None for q,u,ab in choices): stats["some unresolved kernel"]+=1
        solved=[(q,u,ab[0]) for q,u,ab in choices if ab is not None]
        if not solved: continue
        cap=min(A.shape[1] for q,u,A in solved)
        dims[cap]+=1
        if cap!=d: continue
        systems=[h.signed(A) for q,u,A in solved if A.shape[1]==d]
        normalsets.update(systems)
        if d==2:
            best=max(map(h.interior_moves,systems))
            label="interior anchor forces fourth" if best>=3 else f"unresolved, {best} forced moves"
        else:
            label="dimension-four displacement system"
        stats[label]+=1
        samples.setdefault(label,(p,[(q,u.bit_count(),A.shape[1]) for q,u,A in solved]))
    print("stratum",d,"counts",dict(stats),"minimum displacement upper bounds",sorted(dims.items()),
          "distinct signed systems of target dimension",len(normalsets),"examples",samples,
          "seconds",round(time.monotonic()-start,1),flush=True)
```
