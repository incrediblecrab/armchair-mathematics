```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from shutil import which
from pysat.solvers import Minisat22

C = range(4)
patterns = [(0,1,0,1), (0,1,0,2), (0,1,2,1), (0,1,2,3)]
def var(v, c):
    return 4*v+c+1

def incidence(faces):
    sides = defaultdict(list)
    for t in faces:
        for i in range(3):
            u,v,w = t[i],t[(i+1)%3],t[(i+2)%3]
            sides[tuple(sorted((u,v)))].append(w)
    return sides

def solver(n, edges):
    N = [set() for _ in range(n)]
    for u,v in edges:
        N[u].add(v)
        N[v].add(u)
    clauses = []
    for v in range(n):
        lit = [var(v,c) for c in C]
        clauses.append(lit)
        clauses.extend([-a,-b] for a,b in combinations(lit,2))
        r = min(3,len(N[v]))
        if r:
            for forbidden in combinations(C,r-1):
                clauses.append([-(4*n+v+1)] +
                               [var(w,c) for w in N[v] for c in C if c not in forbidden])
    return Minisat22(bootstrap_with=clauses)

def guarded_faces(q,m,n):
    a,x,b,y = q
    path = [x]+list(range(n,n+m-1))+[y]
    fresh = n+m-1
    faces = []
    for p,r in zip(path,path[1:]):
        for pole in (a,b):
            t = (pole,p,r)
            faces.extend((t[i],t[(i+1)%3],fresh) for i in range(3))
            fresh += 1
    return fresh,faces

def accepts(mask,m):
    return bool(mask & (7 if m==2 else 11))

for m in (2,3):
    q = (0,1,2,3)
    n,F = guarded_faces(q,m,4)
    cnt = 0
    with solver(n,incidence(F)) as s:
        active = list(range(4*n+1,5*n+1))
        for t in product(C,repeat=4):
            got = s.solve(assumptions=active+[var(v,c) for v,c in zip(q,t)])
            a,x,b,y = t
            expected = not ({a,b}&{x,y}) and (a==b or (x==y)==(m%2==0))
            assert got==expected,(m,t)
            cnt += got
    print("full gadget, m, accepted labeled tuples / 256:",m,cnt,flush=True)

@lru_cache(None)
def triang(P):
    if len(P)<3:
        return ((),)
    return tuple(((P[0],P[i],P[-1]),)+L+R
                 for i in range(1,len(P)-1)
                 for L in triang(P[:i+1]) for R in triang(P[i:]))

stats = defaultdict(Counter)
masks = defaultdict(Counter)
def examine(family,n,F):
    F = tuple(F)
    E = incidence(F)
    assert max(map(len,E.values()))<=2 and n<=12
    stats[family]["disks"] += 1
    with solver(n,E) as s:
        for (u,v),opp in E.items():
            if len(opp)!=2:
                continue
            x,y = opp
            q = (u,x,v,y)
            assert len(set(q))==4
            # Deleting uv changes only corner neighborhoods, which are disabled.
            active = [(4*n+i+1)*(-1 if i in q else 1) for i in range(n)]
            mask = sum((1<<j) for j,t in enumerate(patterns)
                       if s.solve(assumptions=active+[var(i,c) for i,c in zip(q,t)]))
            swapped = (mask&9) | ((mask&2)<<1) | ((mask&4)>>1)
            for Q,M in [(q,mask),((x,u,y,v),swapped)]:
                masks[family][M] += 1
                for m in (2,3):
                    if accepts(M,m):
                        continue
                    a,z,b,w = Q
                    remaining = [t for t in F if not (u in t and v in t)]
                    nn,fill = guarded_faces(Q,m,n)
                    EE = set(E)-{(u,v)}
                    EE.update(incidence(fill))
                    with solver(nn,EE) as check:
                        assert not check.solve(assumptions=list(range(4*nn+1,5*nn+1)))
                    print("CANDIDATE",family,"n =",n,"original bounded triangles =",F,
                          "deleted edge =",(u,v),"cyclic (a,x,b,y) =",Q,"m =",m,
                          "frame mask =",M,"full graph UNSAT; edges =",sorted(EE),flush=True)
                    raise SystemExit

def out(f):
    print(f,"disks",stats[f]["disks"],"oriented holes",sum(masks[f].values()),
          "mask histogram",sorted(masks[f].items()),flush=True)

# All polygon triangulations through 12 vertices, one per dihedral orbit.
for n in range(4,13):
    seen = set()
    for F in triang(tuple(range(n))):
        key = tuple(sorted(tuple(sorted(t)) for t in F))
        if key in seen:
            continue
        for sign in (-1,1):
            for d in range(n):
                seen.add(tuple(sorted(tuple(sorted((d+sign*v)%n for v in t)) for t in F)))
        examine("polygon",n,F)
out("polygon")

def split(q,bit):
    a,b,c,d = q
    return ((a,b,d),(b,c,d)) if bit else ((a,b,c),(a,c,d))

# Every choice of diagonals in every rectangular vertex grid of area <=12.
for h in range(2,4):
    for w in range(h,12//h+1):
        squares = [(i*w+j,i*w+j+1,(i+1)*w+j+1,(i+1)*w+j)
                   for i in range(h-1) for j in range(w-1)]
        for bits in product(range(2),repeat=len(squares)):
            examine("grid",h*w,[t for q,k in zip(squares,bits) for t in split(q,k)])
out("grid")

# Two concentric k-cycles, matching spokes; triangulate every annular tile.
# Fill the central k-gon by each polygon triangulation or by a central fan.
for k in range(3,7):
    inner = tuple(range(k,2*k))
    caps = [(2*k,ts) for ts in triang(inner)]
    if 2*k+1<=12:
        caps.append((2*k+1,tuple((inner[i],inner[(i+1)%k],2*k) for i in range(k))))
    tiles = [(i,(i+1)%k,inner[(i+1)%k],inner[i]) for i in range(k)]
    for bits in product(range(2),repeat=k):
        ring = tuple(t for q,b in zip(tiles,bits) for t in split(q,b))
        for n,cap in caps:
            examine("annular",n,ring+cap)
out("annular")

# Open and cyclic fans with every subset of original triangles guarded,
# within the frame size bound. Existing guards retain their actual constraints.
for closed in (False,True):
    for k in range(3,12):
        fan = [(k,i,(i+1)%k) for i in range(k if closed else k-1)]
        for r in range(min(len(fan),11-k)+1):
            for I in combinations(range(len(fan)),r):
                i2v = dict(zip(I,range(k+1,k+1+r)))
                F = []
                for i,t in enumerate(fan):
                    if i not in i2v:
                        F.append(t)
                    else:
                        F.extend((t[j],t[(j+1)%3],i2v[i]) for j in range(3))
                examine("fan",k+1+r,F)
out("fan")
print("available for exhaustive disk generation:",{x:which(x) for x in ("plantri","g++","clang++")})
```
