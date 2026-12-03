```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import gcd

# Complete the cyclically symmetric paired-hexagon search. All six block
# offsets vary independently in {-1,0,1}, and all six lane rotations vary.
# Rotate spine B to normalize the ab lane rotation to 0; reflect the
# column coordinate to normalize its block offset to 0 or +1.
rot = [(0,)+s for s in product(range(3), repeat=5)]
ALL = (1 << len(rot))-1
macro = ((0,1),(0,1),(0,1),(0,0),(1,1),(1,0))
rows = [(R,C,((0,2),(0,3),(1,3),(1,R),(C,2),(5-C,1-R)))
        for R,C in product((0,1),(2,3))]

def lane(t,j):
    return 3*t+j%3

base = set()
for t,j in product((0,2),range(3)):
    for x in (lane(t,j),lane(t,j+1)):
        y = lane(t+1,j)
        base.update(((x,y),(y,x)))

# Only the two endpoint hexagons need be marked in a heavy test.
# With <=1 deletion in their union, both hexagons remain connected and
# at least one of the other two parallel matching arcs survives.
# For intact connectivity, only a double deletion in ONE hexagon can
# split a cell. In every other case the intact macro test suffices.
local = {}
for cells in ((0,), (1,), (0,1)):
    V = [x for x in range(12) if x//6 in cells]
    left = [0]*12
    right = [0]*12
    nbits = 0
    for h in range(3):
        for S in combinations(V,h):
            unseen = set(V)-set(S)
            comps = []
            while unseen:
                x = unseen.pop()
                stack,comp = [x],[x]
                while stack:
                    x = stack.pop()
                    for y in tuple(unseen):
                        if (x,y) in base:
                            unseen.remove(y)
                            stack.append(y)
                            comp.append(y)
                comps.append(comp)
            for z in range(1,(1<<len(comps))-1):
                bit = 1<<nbits
                nbits += 1
                for j,comp in enumerate(comps):
                    side = left if z>>j&1 else right
                    for x in comp:
                        side[x] |= bit
    U = (1<<nbits)-1
    zero,one,rectangle = {},{},{}
    for t,u in product(range(4),repeat=2):
        bad = 0
        for r in range(3):
            seen = single = 0
            for j in range(3):
                cross = left[lane(t,j)] & right[lane(u,j+r)]
                single = (single & ~cross) | (cross & ~seen)
                seen |= cross
            zero[t,u,r],one[t,u,r] = U^seen,single
            bad |= seen
        rectangle[t,u] = U^bad
    local[cells] = U,zero,one,rectangle

def pack(flags):
    return int.from_bytes(bytes(sum(int(x)<<j for j,x in enumerate(flags[i:i+8]))
                                for i in range(0,len(flags),8)), "little")

@lru_cache(None)
def valid(p,localA,localB):
    pairs = rows[p][2]
    def allowed(rs):
        for j,islocal in ((3,localA),(4,localB)):
            if islocal:
                t,u = pairs[j]
                x,y = lane(t,0),lane(u,rs[j])
                if x == y or (x,y) in base:
                    return False
        return True
    return pack([allowed(rs) for rs in rot])

def closure(adj):
    a = adj[:]
    for i,ai in enumerate(a):
        bit = 1<<i
        for j in range(len(a)):
            if a[j]&bit:
                a[j] |= ai
    return a

def ring_edges(L,ds):
    return [[(2*i+t,2*((i+d)%L)+u) for i in range(L)]
            for (t,u),d in zip(macro,ds)]

def torso(edges,L,B):
    # Direct matchings between marked cells retain their lane identity.
    # A path with nonempty, entirely unmarked interior induces a complete
    # bipartite relation between its first and last marked lane triples.
    normal = set(range(2*L))-set(B)
    adj = [(1<<i if i in normal else 0) for i in range(2*L)]
    enter,leave,direct = [],[],[]
    for t,es in enumerate(edges):
        for x,y in es:
            if x in normal and y in normal:
                adj[x] |= 1<<y
            elif x in normal:
                leave.append((x,t))
            elif y in normal:
                enter.append((t,y))
            else:
                direct.append(t)
    reach = closure(adj)
    rect = tuple((s,t) for s,x in enter for y,t in leave if reach[x]>>y&1)
    return tuple(sorted(direct)),rect

@lru_cache(None)
def choices(cells,p,direct,mark):
    U,zero,one,_ = local[cells]
    pairs = rows[p][2]
    ans = []
    for rs in rot:
        a = U
        for t in direct:
            a &= (one if t == mark else zero)[*pairs[t],rs[t]]
        ans.append(a)
    return ans

@lru_cache(None)
def flags(cells,p,direct,mark,rect):
    U,_,_,rz = local[cells]
    for t,u in rect:
        U &= rz[t,u]
    return pack([bool(U & a) for a in choices(cells,p,direct,mark)])

def query(cells,p,sig,mark=-1):
    direct,rect = sig
    pairs = rows[p][2]
    rr = tuple(sorted({(pairs[s][0],pairs[t][1]) for s,t in rect}))
    return flags(cells,p,direct,mark,rr)

def clean_signature(J,ds):
    # Non-wrapping run of J >= 2 clean columns. Its four terminals are
    # the two vertices of its first and last columns. Appending a column
    # and taking transitive closure depends only on this terminal relation.
    n = 2*J
    adj = [1<<i for i in range(n)]
    for (t,u),d in zip(macro,ds):
        for i in range(max(0,-d),min(J,J-d)):
            adj[2*i+t] |= 1<<(2*(i+d)+u)
    a = closure(adj)
    B = (0,1,n-2,n-1)
    return sum(((a[x]>>y)&1)<<(4*i+j)
               for i,x in enumerate(B) for j,y in enumerate(B))

def direct_check(L,p,ds,rs,expected):
    pairs = rows[p][2]
    n = 12*L
    V = range(n)
    E = {(12*i+x,12*i+y) for i in range(L) for x,y in base}
    E.update((12*i+lane(t,j),12*((i+d)%L)+lane(u,j+r))
             for (t,u),d,r in zip(pairs,ds,rs) for i,j in product(range(L),range(3)))
    out = [[] for _ in V]
    inc = [[] for _ in V]
    for x,y in E:
        out[x].append(y)
        inc[y].append(x)
    degrees = Counter((len(inc[x]),len(out[x])) for x in V)
    assert degrees == {(3,4):6*L,(4,3):6*L} and len(E)==42*L
    ss = [S for h in range(3) for S in combinations(V,h)]
    def reach(adj,x,S,ban=None):
        seen,stack = {x},[x]
        while stack:
            a = stack.pop()
            for b in adj[a]:
                if b not in S and b not in seen and (a,b)!=ban:
                    seen.add(b)
                    stack.append(b)
        return seen
    for S in ss:
        x = next(x for x in V if x not in S)
        assert all(len(reach(adj,x,S))==n-len(S) for adj in (out,inc))
    w = []
    for (t,u),d,r in zip(pairs[:3],ds,rs):
        e = x,y = lane(t,0),12*(d%L)+lane(u,r)
        S = next((S for S in ss if x not in S and y not in S and
                  y not in reach(out,x,S,e)),None)
        w.append((e,S))
    assert sum(S is not None for e,S in w)==expected
    print("BFS verified: L,R,C,offsets,rotations",L,*rows[p][:2],ds,rs,
          "intact tests",len(ss),"ab/ad/cd representative separators",w,flush=True)

best = -1
history = {}
for L in range(1,31):
    vals = (0,) if L==1 else (0,1) if L==2 else (-1,0,1)
    params = [(a,)+d for a in ((0,) if L==1 else (0,1))
              for d in product(vals,repeat=5)]
    if L>=5:
        # Keep columns -1,0,+1 explicit; every marked cell is there.
        # All other columns form one clean run. Each neighbor of a marked
        # cell outside the explicit window is a terminal of that run.
        # Macro connectivity depends on parity at most once L >= 3:
        # its step subgroup is generated by the five integers used below,
        # all in [-2,2]. The all-zero case is disconnected for L>1.
        key = (L%2,tuple(clean_signature(L-3,d) for d in params))
        if key in history:
            print("EXACT clean terminal vectors and parity repeat: L",L,
                  "equals",history[key],"period",L-history[key],
                  "for every offset tuple; no new later outcomes.",flush=True)
            break
        history[key] = L
    hist = Counter()
    planted = Counter()
    for ds in params:
        E = ring_edges(L,ds)
        macro_ok = gcd(L,ds[3],ds[4],*(ds[i]+ds[5] for i in range(3)))==1
        singles = [torso(E,L,(v,)) for v in (0,1)]
        doubles = {d:torso(E,L,(0,2*(d%L)+1)) for d in set(ds[:3])}
        for p in range(4):
            keep = valid(p,ds[3]%L==0,ds[4]%L==0)
            ok = keep if macro_ok else 0
            for c in (0,1):
                if ok:
                    ok &= ~query((c,),p,singles[c])
            m = [query((0,1),p,doubles[ds[t]],t) for t in range(3)]
            bins = [ALL]
            for z in m:
                nxt = [0]*(len(bins)+1)
                for j,b in enumerate(bins):
                    nxt[j] |= b & ~z
                    nxt[j+1] |= b & z
                bins = nxt
            for j,b in enumerate(bins):
                hits = ok&b
                hist[True,j] += hits.bit_count()
                hist[False,j] += (keep&~ok&b).bit_count()
                if ds==(1,0,0,0,0,0):
                    planted[j] += hits.bit_count()
                if hits and j>best:
                    best = j
                    i = (hits&-hits).bit_length()-1
                    direct_check(L,p,ds,rot[i],j)
                    if best==3:
                        print("CERTIFIED COUNTEREXAMPLE; translations give every heavy witness;"
                              " all other arcs have tail outdegree or head indegree 3.")
                        raise SystemExit
    print("L",L,"scores 0,3,6,9: not intact / intact",
          [[hist[ok,j] for j in range(4)] for ok in (False,True)],
          "planted intact",[planted[j] for j in range(4)],flush=True)
```
