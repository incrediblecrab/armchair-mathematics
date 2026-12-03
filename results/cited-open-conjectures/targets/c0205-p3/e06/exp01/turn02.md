```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import networkx as nx

# k=4: p=0, transpose to r>=s. F=R x C, Q=X x Y.
# r+s=13, d=m-4n>=r, and d+q=|F|<=12. Q contains a 4-matching:
# a smaller vertex cover would separate the two banks after <4 deletions.
k, n, t = 4, 13, 10

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def subs(m):
    w = m
    while True:
        yield w
        if not w:
            break
        w = (w-1) & m

def cols(rows, width):
    return tuple(sum(1 << i for i,v in enumerate(rows) if v >> j & 1)
                 for j in range(width))

def unions(rows):
    u = [0]*(1 << len(rows))
    for a in range(1,len(u)):
        z = a & -a
        u[a] = u[a ^ z] | rows[z.bit_length()-1]
    return u

def component_key(g, rowset):
    def rooted(v,p):
        return ("r" if v in rowset else "c") + "(" + "".join(
            sorted(rooted(w,v) for w in g[v] if w != p)) + ")"
    return min(rooted(v,None) for v in g)

@lru_cache(None)
def trees(size):
    gg = [nx.empty_graph(1)] if size == 1 else nx.nonisomorphic_trees(size)
    out = []
    for g in gg:
        color = nx.bipartite.color(g)
        seen = set()
        for b in (0,1):
            rr = [v for v in g if color[v] == b]
            cc = [v for v in g if color[v] != b]
            key = component_key(g,set(rr))
            if key not in seen:
                seen.add(key)
                out.append((len(rr),len(cc),tuple(sum(1<<j for j,v in enumerate(cc)
                            if g.has_edge(u,v)) for u in rr)))
    return out

@lru_cache(None)
def forests(r,s,h):
    parts = [(13,)] if h == 12 else [(z,13-z) for z in range(1,7)]
    assert h in (11,12)
    out = []
    for sizes in parts:
        for cs in product(*(trees(z) for z in sizes)):
            if sum(v[0] for v in cs) != r:
                continue
            shift = 0
            rows = []
            for _,width,lines in cs:
                rows.extend(u << shift for u in lines)
                shift += width
            assert len(rows)==r and shift==s
            out.append(tuple(rows))
    return out

def small_blocks(s,r,q):
    # For q=5 a 4-matching plus any one other edge is still a forest.
    # Canonicalize components with colors, including all isolates.
    base = tuple(1<<i if i<k else 0 for i in range(s))
    if q==k:
        return [base]
    assert q==k+1
    reps = {}
    for i,j in product(range(s),range(r)):
        if base[i] >> j & 1:
            continue
        lines = list(base)
        lines[i] |= 1<<j
        g = nx.empty_graph(s+r)
        g.add_edges_from((x,s+y) for x,v in enumerate(lines) for y in bits(v))
        key = tuple(sorted(component_key(g.subgraph(c), set(range(s)))
                           for c in nx.connected_components(g)))
        reps.setdefault(key,tuple(lines))
    return list(reps.values())

def rectangles(Q,r,s):
    # Candidate (numbers of X rows, Y columns) for each heavy-block
    # projection. Retain the actual Q zero-rectangle test, not just degrees.
    qc = cols(Q,r)
    NQ, NQt = unions(Q),unions(qc)
    allX,allY = (1<<s)-1,(1<<r)-1
    shapes = defaultdict(set)
    for I in range(1<<s):
        i = I.bit_count()
        bmax = min((s-k-1+Q[x].bit_count() for x in bits(I)), default=s)
        for J in subs(allY ^ NQ[I]):
            j = J.bit_count()
            amax = min((r-k-1+qc[y].bit_count() for y in bits(J)), default=r)
            for a in range(1,min(amax,r,t-i-j-1)+1):
                b = t-i-j-a
                if b<1 or b>min(s,bmax):
                    continue
                # A non-endpoint slack line in the selected rectangle must
                # fit all >=k+2 entries outside the opposite selected lines.
                if a+i < (3 if a>=2 else 2) or b+j < (3 if b>=2 else 2):
                    continue
                # L minus the tail must cover every column outside the
                # rectangle, by expansion. With a=1 only X can cover Y\J.
                # The transpose applies to b=1.
                if a==1 and (allY ^ J) & ~NQ[I]:
                    continue
                if b==1 and (allX ^ I) & ~NQt[J]:
                    continue
                shapes[a,b].add((i,j))
    @lru_cache(None)
    def costs(a,b,icap,jcap,izero,jzero):
        return tuple((i,j) for i,j in shapes[a,b]
                     if i<=icap and j<=jcap and (i or izero) and (j or jzero))
    return costs

def classify(F,s,Q,costs,d):
    r = len(F)
    f = cols(F,s)
    U,V = unions(F),unions(f)
    allR,allC = (1<<r)-1,(1<<s)-1
    if any((z := allC ^ U[A]) and A.bit_count()+z.bit_count()>=t
           for A in range(1,1<<r)):
        return "empty F rectangle"
    # Capacity of each slack line for missing entries in the mixed block.
    jc = [r+v.bit_count()-k-2 for v in F]
    ic = [s+v.bit_count()-k-2 for v in f]
    if min(jc+ic)<0:
        return "slack degree impossible"
    jmin = [min((jc[i] for i in bits(A)), default=0) for A in range(1<<r)]
    imin = [min((ic[j] for j in bits(B)), default=0) for B in range(1<<s)]
    opts = {(i,j):set() for i,v in enumerate(F) for j in bits(v)}
    for A in range(1,1<<r):
        a = A.bit_count()
        Z = allC ^ U[A]
        for j in bits(U[A]):
            z = f[j] & A
            if z & (z-1):
                continue
            i = z.bit_length()-1
            cj = 1<<j
            for extra in subs(Z):
                B = extra | cj
                b = B.bit_count()
                if a+b>t:
                    continue
                # If I=0, C\B must be covered by the other heavy rows.
                # If J=0, R\A must be covered by the other heavy columns.
                opts[i,j].update(costs(a,b,imin[B],jmin[A],
                                       U[A^z] == allC^B, V[extra] == allR^A))
    if not all(opts.values()):
        return "no sole rectangle"
    # Lemma 2.1: witnesses sharing a head use disjoint X rows, all
    # missing in that C column; witnesses sharing a tail use disjoint
    # Y columns, all missing in that R row.
    dom = []
    for (x,y),o in opts.items():
        pareto = [(a,b) for a,b in o if not any((c,e)!=(a,b) and
                   c<=a and e<=b for c,e in o)]
        dom.append((x,y,pareto))
    dom.sort(key=lambda z:(len(z[2]),-min(a+b for a,b in z[2])))
    q = sum(v.bit_count() for v in Q)
    IX, JY = s*(s-k-1)+q, r*(r-k-1)+q
    if sum(min(a+b for a,b in o) for _,_,o in dom)>IX+JY:
        return "total missing-entry budget"
    def pack(pos, im, jm):
        if pos==len(dom):
            return True
        x,y,o = dom[pos]
        for a,b in o:
            if a<=min(im,ic[y]) and b<=min(jm,jc[x]):
                ic[y]-=a
                jc[x]-=b
                ok = pack(pos+1,im-a,jm-b)
                ic[y]+=a
                jc[x]+=b
                if ok:
                    return True
        return False
    return "needs completion" if pack(0,IX,JY) else "line missing-entry budgets"

for r,s in [(7,6),(8,5)]:
    for d in range(r,9):
        for q in range(4,13-d):
            Fs = forests(r,s,d+q)
            Qs = small_blocks(s,r,q)
            total = Counter()
            first = None
            for Q in Qs:
                costs = rectangles(Q,r,s)
                for F in Fs:
                    result = classify(F,s,Q,costs,d)
                    total[result] += 1
                    if result=="needs completion" and first is None:
                        first = (F,Q)
            print("r,s,d,q =", (r,s,d,q), "F,Q counts =", (len(Fs),len(Qs)),
                  "prefix counts =", dict(total), "first survivor =", first, flush=True)
```
