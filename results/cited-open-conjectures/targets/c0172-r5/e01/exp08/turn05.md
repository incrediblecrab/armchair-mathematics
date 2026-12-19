```python
from collections import Counter, defaultdict, deque
from itertools import combinations, product
import numpy as np

# Check the exceptional closures of length 1 and 2 on the actual simple
# quotient. Two coincident neighbors count once; a loop is not a neighbor.
def edge(a,b):
    return min(a,b),max(a,b)

def tri(*v):
    return tuple(sorted(v))

def inc(F):
    D = defaultdict(list)
    for a,b,c in F:
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            D[edge(x,y)].append(z)
    return D

def cap(n,h,p=None):
    if p is None:
        return {tri(h,i,(i+1)%n) for i in range(n)}
    return {tri(p,(p+i)%n,(p+i+1)%n) for i in range(1,n-1)}

def roots(F):
    for (x,y),(a,b) in inc(F).items():
        D = inc(F-{tri(x,y,a),tri(x,y,b)})
        out = (x,a,y,b)
        for i,h in enumerate(out):
            for d in (1,-1):
                l,r = out[(i-d)%4],out[(i+d)%4]
                ix,q,seen = {h:0,l:1,r:2},deque([(h,l)]),set()
                while q:
                    u,v = q.popleft()
                    for w in D[edge(u,v)]:
                        f = tri(u,v,w)
                        if f not in seen:
                            seen.add(f)
                            if w not in ix:
                                ix[w] = len(ix)
                            q.extend(((u,w),(w,v)))
                yield tuple(sorted(edge(ix[u],ix[v]) for u,v in D))

hexes = set(roots(cap(6,6)|cap(6,7)))
pent = set()
for p,q in product([None,*range(5)],repeat=2):
    A,B = cap(5,5,p),cap(5,6,q)
    if len(inc(A).keys() & inc(B).keys()) != 5:
        continue
    F,D = A|B,inc(A|B)
    for (x,y),(a,b) in D.items():
        if edge(a,b) not in D:
            pent.add(frozenset(F-{tri(x,y,a),tri(x,y,b)}|{tri(a,b,x),tri(a,b,y)}))
pents = {E for F in pent for E in roots(F)}
small = {"W":((0,1),(0,2),(1,2))}
for tag,alphabet in (("H",hexes),("P",pents)):
    small.update({tag+str(i):E for i,E in enumerate(sorted(alphabet))})
assert len(small)==82

cells = []
for j in range(8):
    E = [(0,3) if j<4 else (1,2)] + [(i,2+i) for i in (0,1) if j&(1<<i)]
    lo = tuple(sum(1<<(w-2) for z,w in E if z==i) for i in (0,1))
    up = tuple(sum(1<<z for z,w in E if w==i) for i in (2,3))
    cells.append((E,lo,up))

def pick(s,x,y):
    return ((1<<x) if s&1 else 0) | ((1<<y) if s&2 else 0)

def extend(j,S):
    (du,dv),rec = S
    _,lo,up = cells[j]
    tu,tv = min(3,1+du+up[0].bit_count()),min(3,1+dv+up[1].bit_count())
    result = set()
    for x,y in product(range(4),repeat=2):
        ku,kv = pick(up[0],x,y),pick(up[1],x,y)
        for u,v,a,b in rec:
            if ((a|(1<<v)|ku).bit_count() >= tu and
                (b|(1<<u)|kv).bit_count() >= tv):
                result.add((x,y,pick(lo[0],u,v),pick(lo[1],u,v)))
    return tuple(s.bit_count() for s in lo),frozenset(result)

base = ((0,0),frozenset((x,y,0,0) for x,y in product(range(4),repeat=2)))
paths,todo = {base:()},deque([base])
while todo:
    S = todo.popleft()
    for j in range(8):
        T = extend(j,S)
        if T not in paths:
            paths[T] = (j,)+paths[S]
            todo.append(T)
assert len(paths)==29

def build_notch(word):
    E = list(small["W"])
    for i,j in enumerate(word):
        E.append((3+2*i,4+2*i))
        E.extend((1+2*i+a,1+2*i+b) for a,b in cells[j][0])
    return tuple(sorted(E))

def quotient(tiles):
    k = len(tiles)
    E,n = set(),1+k
    for i,tile in enumerate(tiles):
        d = {0:0,1:1+i,2:1+(i+1)%k}
        for v in range(3,1+max(map(max,tile))):
            d[v] = n
            n += 1
        for a,b in tile:
            if d[a]!=d[b]:
                E.add(edge(d[a],d[b]))
    return tuple(sorted(E))

pc = np.array([s.bit_count() for s in range(16)],dtype=np.uint8)
def enumerate_maps(E,private_only):
    n = 1+max(map(max,E))
    z = np.arange(4**(n-1),dtype=np.uint32)
    col = [np.zeros_like(z)]+[(z>>(2*i))&3 for i in range(n-1)]
    ok = np.ones(z.shape,dtype=bool)
    masks,degs = [],[]
    for v in range(n):
        N = [a+b-v for a,b in E if v in (a,b)]
        m = np.bitwise_or.reduce([1<<col[w] for w in N])
        masks.append(m)
        degs.append(len(N))
        if not private_only or v>=3:
            ok &= pc[m]>=min(3,len(N))
    if not private_only:
        return bool(ok.any())
    code = (col[1]<<14)|(col[2]<<12)|(masks[1]<<8)|(masks[2]<<4)|masks[0]
    R = [(s>>14,(s>>12)&3,(s>>8)&15,(s>>4)&15,s&15)
         for s in map(int,np.unique(code[ok]))]
    return (degs[1],degs[2],degs[0]),(1,2) in E,R

def fold_bottom(j,S):
    # After x0=y0=q, each upper endpoint sees q once, not once per old edge.
    (du,dv),rec = S
    pu,pv = map(bool,cells[j][2])
    tu,tv = min(3,1+du+pu),min(3,1+dv+pv)
    tq = min(3,1+pu+pv)
    for q in range(4):
        for u,v,a,b in rec:
            if ((a|(1<<v)|((1<<q) if pu else 0)).bit_count() >= tu and
                (b|(1<<u)|((1<<q) if pv else 0)).bit_count() >= tv and
                (1|((1<<u) if pu else 0)|((1<<v) if pv else 0)).bit_count() >= tq):
                return True
    return False

onebad = []
for tag,E in small.items():
    if not enumerate_maps(quotient([E]),False):
        onebad.append((tag,quotient([E])))
folds = 0
for S,word in paths.items():
    for j in range(8):
        yes = fold_bottom(j,S)
        folds += yes
        if not word or not yes:
            G = quotient([build_notch((j,)+word)])
            assert yes == enumerate_maps(G,False)
            if not yes:
                onebad.append(((j,)+word,G))
print("one-seam direct W/H/P: accepted",len(small)-sum(isinstance(t,str) for t,_ in onebad),
      "of",len(small),"; nonempty notch first-cell/suffix classes:",folds,"of",8*len(paths),
      "; empty notch=W",flush=True)

def organize(d,lr,R):
    by = defaultdict(set)
    for l,r,a,b,h in R:
        by[l,r].add((a,b,h))
    return d,lr,by

profiles = {t:organize(*enumerate_maps(E,True)) for t,E in small.items()}
actual_edges = dict(small)
for S,w in paths.items():
    if not w:
        continue
    (dx,dy),rec = S
    profiles[("N",w)] = organize((2+dx,2+dy,2),True,
        [(x,y,1|(1<<y)|a,1|(1<<x)|b,(1<<x)|(1<<y)) for x,y,a,b in rec])
    actual_edges[("N",w)] = build_notch(w)

def two(A,B):
    (la,ra,ha),lr,P = A
    (lb,rb,hb),rl,Q = B
    # Common neighbors at a seam: the hub, and possibly the opposite seam.
    t = (min(3,la+rb-1-(lr and rl)),min(3,ra+lb-1-(lr and rl)),min(3,ha+hb-2))
    for l,r in ((1,2),(1,1),(0,1),(1,0),(0,0)):
        for a,b,h in P.get((l,r),()):
            for c,d,g in Q.get((r,l),()):
                if ((a|d).bit_count()>=t[0] and (b|c).bit_count()>=t[1]
                    and (h|g).bit_count()>=t[2]):
                    return True,t
    return False,t

hist,twobad = Counter(),[]
tags = list(profiles)
for i,u in enumerate(tags):
    for v in tags[i:]:
        yes,t = two(profiles[u],profiles[v])
        hist[tuple(sorted(t)),yes] += 1
        if not yes:
            twobad.append(((u,v),quotient([actual_edges[u],actual_edges[v]])))
for u,v in (("W","W"),("P71","W"),(("N",(2,)),("N",(7,)))):
    assert two(profiles[u],profiles[v])[0] == enumerate_maps(quotient([actual_edges[u],actual_edges[v]]),False)
print("two-seam representatives:",len(tags),"unordered pairs:",sum(hist.values()),
      "histogram (sorted thresholds, acceptance):",sorted(hist.items()),flush=True)
if onebad or twobad:
    import networkx as nx
    from pysat.solvers import Solver
    for tag,E in (onebad+twobad)[:5]:
        G = nx.Graph(E)
        def var(v,c):
            return 1+4*v+c
        clauses = []
        for v in G:
            clauses.append([var(v,c) for c in range(4)])
            clauses.extend([-var(v,a),-var(v,b)] for a,b in combinations(range(4),2))
            t = min(3,G.degree(v))
            for S in combinations(range(4),t-1):
                clauses.append([var(w,c) for w in G[v] for c in range(4) if c not in S])
        with Solver(bootstrap_with=clauses) as solver:
            sat = solver.solve()
        planar,emb = nx.check_planarity(G)
        seen,faces = set(),[]
        if planar:
            for a,b in emb.edges():
                if (a,b) not in seen:
                    faces.append(emb.traverse_face(a,b,seen))
        print("rejected",tag,"edges",E,"independent SAT",sat,"planar",planar,
              "face walks",faces,flush=True)
else:
    print("Every tested simple short quotient accepts, including arbitrary notch depth.")
```
