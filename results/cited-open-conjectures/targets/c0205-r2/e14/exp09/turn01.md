```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache

# x,y count outdegree-3 and indegree-3 vertices per lobe; p counts the rest.
# q counts X->Y arcs; h counts all heavy arcs per copy, including attachments.
# Counting arcs by degrees gives h >= 3 + max(x,y) + 4*p + q.
# In the heavy split graph of one copy, identify all gate-side vertices.
# The result is a forest: a cycle either already existed, or lifts to a
# path between two distinct gate sides, duplicated through a second copy.
# Hence h <= 8+p. Strong L requires q>=1 if p=0 and both X,Y are nonempty.
profiles = [(x,y,p,q) for x in range(9) for y in range(9-x)
            for p in [8-x-y] for q in range(x*y+1)
            if 3+max(x,y)+4*p+q <= 8+p
            and not (p == 0 and x*y and q == 0)]
print("feasible (x,y,p,q):", profiles, flush=True)
assert profiles == [(4,4,0,1)]

# Both degree lower bounds are attained: augmented degrees (out,in) are
# (3,4) on X and (4,3) on Y. Fix sole bridge x0->y0, X=0..3,Y=4..7.
# Boundary tests on X,Y force |A intersect X|, |B intersect Y| <= 1.
# At least one is positive: eight internal heavy edges cannot form a
# forest on eight vertices. Reversal exchanges the two counts.
bits = [tuple(i for i in range(8) if m >> i & 1) for m in range(256)]
def mask(xs):
    return sum(1 << x for x in xs)

perms = [(0,)+s for s in permutations((1,2,3))]
def terminals(na,nb):
    def orbit(a,b):
        return [(mask(p[i] for i in bits[a]), mask(p[i] for i in bits[b]))
                for p in perms]
    return [(a,b) for a in range(16) for b in range(16)
            if a.bit_count()==na and b.bit_count()==nb and (a,b)==min(orbit(a,b))]

def rect(s,r):
    return sum(r << (8*i) for i in bits[s])

def cuts(A,B):
    local, intrinsic = set(), set()
    bridge = 1 << 4
    for u in range(1,256):
        v = 255 ^ u
        if v:
            intrinsic.add(rect(u,v))
        for terminals_,incoming in ((A,True),(B,False)):
            c = (u & terminals_).bit_count()
            if c >= 3:
                continue
            # A bound fails iff all external lobe neighbors fit in T.
            for T in combinations(bits[v],2-c):
                r = v ^ mask(T)
                local.add(rect(r,u) if incoming else rect(u,r))
    local = sorted(w for w in local if not w & bridge)
    intrinsic = sorted(w for w in intrinsic if not w & bridge)
    supp = [0]*64
    for j,w in enumerate(local+intrinsic):
        b = 1 << j
        while w:
            t = w & -w
            supp[t.bit_length()-1] |= b
            w ^= t
    return supp, (1 << len(local))-1, (1 << (len(local)+len(intrinsic)))-1

@lru_cache(None)
def blocks(low, high, transpose):
    choices = [[m for m in range(16) if not (m>>i & 1)
                and m.bit_count()==3-(low>>i & 1)-int(i==0)] for i in range(4)]
    out = []
    for rows in product(*choices):
        req = tuple(4-(high>>j & 1)-sum(r>>j & 1 for r in rows) for j in range(4))
        if min(req)<0 or max(req)>4:
            continue
        arcs = tuple(8*(4+j)+4+i if transpose else 8*i+j
                     for i,r in enumerate(rows) for j in bits[r])
        out.append((req,arcs))
    return out

@lru_cache(None)
def heavy_forests(ax,by):
    # All eight heavy edges, including heavy attachments to a virtual root.
    links = [(i,8) for i in bits[ax]]+[(4+i,8) for i in bits[by]]
    ans = []
    for edges in combinations(range(16),8-len(links)):
        parent = list(range(9))
        def root(i):
            while parent[i]!=i:
                i=parent[i]
            return i
        for u,v in links+[(4+e//4,e%4) for e in edges]:
            i,j=root(u),root(v)
            if i==j:
                break
            parent[i]=j
        else:
            cols = tuple(sum(e%4==j for e in edges) for j in range(4))
            rows = tuple(sum(e//4==i for e in edges) for i in range(4))
            ans.append((cols,rows,tuple(8*(4+e//4)+e%4 for e in edges)))
    return ans

best = None
for s,t in ((1,0),(1,1)):
    hist = Counter()
    cases = tested = 0
    for (ax,bx),(ay,by) in product(terminals(s,3-t),terminals(3-s,t)):
        cases += 1
        A,B = ax+(ay<<4), bx+(by<<4)
        supp,local,full=cuts(A,B)
        def block_groups(options):
            g=defaultdict(list)
            for req,arcs in options:
                covered=0
                for e in arcs:
                    covered |= supp[e]
                g[req].append((full ^ covered,arcs))
            return g
        P=block_groups(blocks(bx,ax,False))
        Q=block_groups(blocks(ay,by,True))
        for cols,rows,H in heavy_forests(ax,by):
            if cols not in P or rows not in Q:
                continue
            covered=multiple=0
            for e in H:
                multiple |= covered & supp[e]
                covered |= supp[e]
            noH=full ^ covered
            unique=[supp[e] & local & ~multiple for e in H]
            for noP,pa in P[cols]:
                for noQ,qa in Q[rows]:
                    tested+=1
                    bare=noP & noQ
                    if bare & noH:
                        continue
                    # Only local boundary clauses, not intrinsic L-strength
                    # clauses, are allowed to certify an internal heavy arc.
                    rem=sum(not (bare & w) for w in unique)
                    hist[rem]+=1
                    if best is None or rem<best[0]:
                        all_arcs=pa+qa+H+(4,)
                        adj=tuple(sum(1<<(e%8) for e in all_arcs if e//8==i)
                                  for i in range(8))
                        best=(rem, bits[A], bits[B], adj,
                              tuple(divmod(e,8) for e,w in zip(H,unique) if not bare&w))
    print("heavy attachment counts", (s,t), "terminal profiles", cases,
          "degree/forest completions",tested,
          "strong completions by removable internal arcs",sorted(hist.items()),flush=True)
print("best (removable count, entries, exits, adjacency row masks, removable arcs):",best)
```
