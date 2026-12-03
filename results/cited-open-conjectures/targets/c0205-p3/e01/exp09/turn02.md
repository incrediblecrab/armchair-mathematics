```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

# Tree switches. Contract the matching A_i -> B_i. On the p column
# residues take any labeled oriented tree, and lift each edge independently.
# For a lift i -> j swap A_i -> A_(i+a) with B_(j-b) -> B_j,
# a,b in {2,3}. The heavy graph is a forest by construction.
@lru_cache(None)
def rail(m):
    states = [(0, 0, 0)]
    for i in range(m):
        incoming = 1 << (i-1) if i else 0
        outgoing = 1 if i == m-1 else 0  # closing arc m-1 -> 0
        bit = 1 << i
        nxt = []
        for l, r, s in states:
            if not outgoing & r:
                nxt.append((l | bit, r, s))
            if not incoming & l:
                nxt.append((l, r | bit, s))
            if s < 2:
                nxt.append((l, r, s+1))
        states = nxt
    return states

def cutdata(m):
    bycost = [[(l,r) for l,r,c in rail(m) if c == s] for s in range(3)]
    cuts = [(l | (x << m), r | (y << m))
            for s in range(3) for t in range(3-s)
            for l,r in bycost[s] for x,y in bycost[t]
            if (l or x) and (r or y)]
    n = 2*m
    size = (len(cuts)+7)//8
    L = [bytearray(size) for _ in range(n)]
    R = [bytearray(size) for _ in range(n)]
    for j,(l,r) in enumerate(cuts):
        pos, bit = j//8, 1 << (j%8)
        for i in range(n):
            if l >> i & 1:
                L[i][pos] |= bit
            if r >> i & 1:
                R[i][pos] |= bit
    L = [int.from_bytes(v,'little') for v in L]
    R = [int.from_bytes(v,'little') for v in R]
    return cuts, [[l & r for r in R] for l in L], (1 << len(cuts))-1

def oriented_trees(p):
    for edges in combinations(combinations(range(p),2), p-1):
        reach = {0}
        for _ in range(p):
            for i,j in edges:
                if i in reach or j in reach:
                    reach.update((i,j))
        if len(reach) == p:
            for signs in product(range(2),repeat=p-1):
                yield tuple((j,i) if s else (i,j) for (i,j),s in zip(edges,signs))

def members(z):
    return [i for i in range(z.bit_length()) if z >> i & 1]

def search(p,t,all_lifts):
    m = p*t
    cuts,bad,U = cutdata(m)

    @lru_cache(None)
    def orbit(u,v):
        h = 0
        for z in range(p,m,p):
            x = (u//m)*m + (u+z)%m
            y = (v//m)*m + (v+z)%m
            h |= bad[x][y]
        return bad[u][v], h

    def unchanged(side):
        forbidden = []
        for i in range(p):
            for a in (2,3):
                u,v = (i,(i+a)%m) if side == 0 else (m+(i-a)%m,m+i)
                x,y = orbit(u,v)
                forbidden.append(x|y)
        full = (1 << len(forbidden))-1
        table = [0]*(full+1)
        table[full] = U
        for used in range(full-1,-1,-1):
            bit = (full ^ used) & -(full ^ used)
            table[used] = table[used|bit] & ~forbidden[bit.bit_length()-1]
        return table

    ga,gb = unchanged(0),unchanged(1)
    count,hist = Counter(),Counter()
    best = (-1,None)
    matches = [(i,m+i) for i in range(p)]
    for tree in oriented_trees(p):
        for lifts in (product(range(t),repeat=p-1) if all_lifts else [(0,)*(p-1)]):
            edges = [(i,j+z*p) for (i,j),z in zip(tree,lifts)]
            heavy = matches + [(i,m+j) for i,j in edges]
            pairs = [orbit(u,v) for u,v in heavy]
            base = U
            for _,other in pairs:
                base &= ~other
            pref = [base]
            for first,_ in pairs:
                pref.append(pref[-1] & ~first)
            h0 = pref[-1]
            hs = [0]*len(heavy)
            suffix = U
            for k in reversed(range(len(heavy))):
                first = pairs[k][0]
                hs[k] = pref[k] & suffix & first
                suffix &= ~first
            useful = h0
            for h in hs:
                useful |= h

            options = []
            for i,j in edges:
                row = []
                for a,b in product((2,3),repeat=2):
                    x,y = (i+a)%m,(j-b)%m
                    first,other = orbit(m+y,x)
                    row.append((1 << (2*i+a-2), 1 << (2*(j%p)+b-2),
                                1 << ((y%p)*m+(x-y)%m), ~(first|other), (a,b)))
                options.append(row)

            def visit(k,ua,ub,rev,ok,params):
                nonlocal best
                if k < len(edges):
                    for aa,bb,rr,good,ab in options[k]:
                        if not ((aa&ua) or (bb&ub) or (rr&rev)):
                            visit(k+1,ua|aa,ub|bb,rev|rr,ok&good,params+(ab,))
                    return
                count["eligible"] += 1
                ok &= ga[ua] & gb[ub]
                if ok & h0:
                    return
                count["strong3"] += 1
                w = [ok & h for h in hs]
                M = sum(map(bool,w[:p]))
                H = sum(map(bool,w[p:]))
                hist[M,H] += 1
                if M+H > best[0]:
                    best = (M+H,(M,H,edges,params))
                if M+H == len(heavy):
                    print("PASS p,t, lifted tree, (a,b) in edge order:",
                          p,t,edges,params, flush=True)
                    print("A_i=i, B_i=m+i; (in,out) A=(3,4), B=(4,3);",
                          "intact cuts of cost <=2:", (ok&h0).bit_count())
                    for e,z in zip(heavy,w):
                        l,r = cuts[(z&-z).bit_length()-1]
                        print("arc,L,S,R",e,members(l),
                              members(((1<<(2*m))-1)^(l|r)),members(r))
                    raise SystemExit
            visit(0,0,0,0,useful,())
    print("tree p,t,all_lifts",p,t,all_lifts,"counts",dict(count),
          "hist (critical matching reps,critical switch reps)",sorted(hist.items()),
          "best",best,flush=True)

for p,t,all_lifts in [(3,2,True),(4,1,True),(3,3,True),(4,2,True),
                      (3,4,True),(4,3,True),(5,1,True),(5,2,False)]:
    search(p,t,all_lifts)
```
