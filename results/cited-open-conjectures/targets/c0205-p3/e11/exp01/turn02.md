```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def subs(m):
    yield m
    while m:
        m = (m-1) & m
        yield m

def key(G, c, mark):
    def rec(v, p):
        return c[v], v == mark, tuple(sorted(rec(w,v) for w in G[v] if w != p))
    return min(rec(v,None) for v in nx.center(G))

parts = defaultdict(list)
for n in range(1,10):
    seen = set()
    for G in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        base = nx.bipartite.color(G)
        for flip in range(2):
            c = {v:base[v]^flip for v in G}
            for mark in [None]+[v for v in G if not c[v]]:
                if any(d > 4+(v == mark) for v,d in G.degree()):
                    continue
                if n > 1 and sum(d == 1 for _,d in G.degree()) > 11-n-(mark is not None):
                    continue
                k = key(G,c,mark)
                if k not in seen:
                    seen.add(k)
                    vs = sorted(G)
                    parts[n].append((tuple(c[v] for v in vs),
                                     -1 if mark is None else vs.index(mark),
                                     tuple((vs.index(v),vs.index(w)) for v,w in G.edges())))

@lru_cache(None)
def coarse(du,dv,sv,rt,rh):
    out = set()
    for sx in range(3):
        sy = 2-sx
        for lx in range(1,7-sx):
            rx = 7-sx-lx
            for ry in range(1,8-sy):
                ly = 8-sy-ry
                if du-1 > lx+sx or dv-1 > ry+sy or 4-du > ly+sy-1 or sv-dv > rx+sx-1:
                    continue
                if (rt and lx != 1) or (rh and ry != 1):
                    continue
                a,b = max(0,4-lx-sx),max(0,4-ry-sy)
                if a > 1+rt or b > 1+rh or max(1,lx*a)+max(1,ry*b) > 4:
                    continue
                out.add(lx+ly)
    return frozenset(out)

# Categories on each shore in its own orientation:
# 0 = active (LX or RY), 1 = separator, 2 = opposite (RX or LY).
patterns = tuple(product(range(3),repeat=4))

@lru_cache(None)
def labelmask(a,s,dup,side):
    mate = 1 if side == 0 else 2
    return sum(1<<i for i,p in enumerate(patterns)
               if p.count(0) == a and p.count(1) == s and
               (dup < 0 or p[0] == p[mate] == dup))

@lru_cache(None)
def row_choices(n,repeat):
    ans = []
    for slots in combinations(range(n),4-repeat):
        for pivot in (slots if repeat else (-1,)):
            ans.append(tuple(int(v in slots)+(v == pivot) for v in range(n)))
    return np.array(ans,dtype=np.int16)

@lru_cache(None)
def colsets(n):
    return np.array([[(t>>v)&1 for v in range(n)] for t in range(1<<n)],dtype=np.int16)

@lru_cache(None)
def hall_tables(n,a,s,repeat,side):
    # For every possible gate-degree vector g and every internal column
    # subset T, tabulate the maximum arcs rows can send into T.
    row = np.arange(n)
    allowed = row[:,None] != row[None,:]
    allowed[:a,a+s:] = False
    cnt = allowed.astype(np.int16) @ colsets(n).T
    G = row_choices(n,repeat)
    cap = (np.minimum(3,cnt).sum(axis=0,dtype=np.int16)
           - (G>0).astype(np.int16) @ (cnt>=3).astype(np.int16)
           - (G==2).astype(np.int16) @ (cnt>=2).astype(np.int16))
    masks = []
    for g in G:
        d = int(np.argmax(g)) if repeat else -1
        cat = -1 if d < 0 else 0 if d < a else 1 if d < a+s else 2
        masks.append(labelmask(int(g[:a].sum()),int(g[a:a+s].sum()),cat,side))
    return cap,masks

@lru_cache(None)
def shore_masks(A,S,B,repeat,side):
    # Within each category, vertices with the same residual column
    # demand are interchangeable for this single-cut margin check.
    n,a,s = len(A+S+B),len(A),len(S)
    caps,masks = hall_tables(n,a,s,repeat,side)
    demand = colsets(n) @ np.array(A+S+B,dtype=np.int16)
    P = 0
    for j in np.flatnonzero(np.all(caps >= demand,axis=1)):
        P |= masks[j]
    # In a mixed fan, precisely 3-s gates leave the active shore set:
    # the S-free path uses one, and each path through an opposite-shore
    # separator uses one. The S-free path also needs an opposite gate.
    if not a or (repeat and a != 1):
        return P,0
    M = sum(1<<i for i,p in enumerate(patterns)
            if p.count(0) == 3-s and 2 in p and (not repeat or p[0] == 0))
    return P,P&M

@lru_cache(None)
def partners(i,rt,rh,sx,ax,ay):
    x = patterns[i]
    sy = 2-sx
    tail = (0,0,2,3) if rt else (0,1,2,3)
    head = (0,1,0,3) if rh else (0,1,2,3)
    if ax and sx + len({head[t] for t in range(4) if x[t] == 0}) < 3:
        return 0
    ans = 0
    for j,y in enumerate(patterns):
        pairs = tuple(zip(x,y))
        if (0,0) in pairs:
            continue
        if ax and ay and ((0,2) not in pairs or (2,0) not in pairs):
            continue
        if ay and sy + len({tail[t] for t in range(4) if y[t] == 0}) < 3:
            continue
        ans |= 1<<j
    return ans

@lru_cache(None)
def all_partners(P,rt,rh,sx,ax,ay):
    ans = 0
    for i in bits(P):
        ans |= partners(i,rt,rh,sx,ax,ay)
    return ans

@lru_cache(None)
def partitions(n):
    out = []
    full = (1<<n)-1
    for s in range(3):
        for sep in combinations(range(n),s):
            S = sum(1<<i for i in sep)
            for A in subs(full^S):
                out.append((A,S,full^S^A))
    return out

def shore_parts(deg,inc,rep,side):
    n = len(deg)
    groups, cross = [], []
    for mask in range(1<<n):
        groups.append(tuple(sorted(deg[i] for i in bits(mask))))
        h = 0
        for i in bits(mask):
            h |= inc[i]
        cross.append(h)
    out = [[],[],[]]
    for A,S,B in partitions(n):
        h = cross[B]
        if not h:
            continue
        P,M = shore_masks(groups[A],groups[S],groups[B],rep,side)
        if P:
            out[S.bit_count()].append((A.bit_count(),B.bit_count(),h,P,M))
    return out

def forest(C):
    col,oldE,oldroot,marks = [],[],[],[]
    for c,m,es in C:
        o = len(col)
        oldroot.append(o)
        col.extend(c)
        if m >= 0:
            marks.append(o+m)
        oldE.extend((o+a,o+b) if c[a] else (o+b,o+a) for a,b in es)
    if sum(col) != 8 or len(marks) != 1:
        return
    order = sorted(range(15),key=col.__getitem__)
    new = {v:i for i,v in enumerate(order)}
    mark = new[marks[0]]
    E = [(new[u],new[v]) for u,v in oldE]
    roots = [new[u] for u in oldroot]
    adj = [[] for _ in order]
    inc = [0]*15
    nb = [0]*15
    for j,(u,v) in enumerate(E):
        for a,b in ((u,v),(v,u)):
            adj[a].append((j,b))
            inc[a] |= 1<<j
            nb[a] |= 1<<b
    deg = [len(x) for x in adj]
    post = []
    def dfs(v,p):
        kids = [(j,w) for j,w in adj[v] if w != p]
        for j,w in kids:
            dfs(w,v)
        post.append((v,kids))
    for root in roots:
        dfs(root,-1)

    def fits(dom):
        rem = [0]*15
        for v,kids in post:
            r = 10-(v == mark)
            for j,w in kids:
                costs = ((12-m if v >= 7 else m-1) for m in dom[j])
                cost = min((z for z in costs if 11-z <= rem[w]),default=100)
                r -= cost
            if r < 0:
                return False
            rem[v] = r
        return True

    pure = [set() for _ in E]
    for side,shore in enumerate((127,255<<7)):
        for U in subs(shore):
            if not U:
                continue
            vs = list(bits(U))
            H = N = 0
            for v in vs:
                H |= inc[v]
                N |= nb[v]
            t = len(vs)
            z = 3-N.bit_count()
            if not 0 <= z <= shore.bit_count()-t:
                continue
            if H.bit_count() < t + ((U>>mark)&1) + 3-3*z:
                continue
            if any(4+(v == mark) > t-1+z+deg[v] for v in vs):
                continue
            for v in vs:
                for j,w in adj[v]:
                    if (nb[w]&U).bit_count() == 1:
                        pure[j].add(t if side else 13-t)

    counts["forests"] += 1
    for rt,rh in product(range(2),repeat=2):
        tag = (rt,rh)
        dom = [coarse(deg[u],deg[v],4+(v == mark),rt,rh) | P
               for (u,v),P in zip(E,pure)]
        if not fits(dom):
            continue
        before[tag] += 1
        # Drop sizes that cannot extend even to coarse tree budgets.
        dom = [{m for m in D if fits(dom[:j]+[{m}]+dom[j+1:])}
               for j,D in enumerate(dom)]
        X = shore_parts([4+(v == mark)-deg[v] for v in range(7)],inc[:7],rt,0)
        Y = shore_parts([4-deg[v] for v in range(7,15)],inc[7:],rh,1)
        options = [set() for _ in E]
        mixed = [set() for _ in E]
        for sx in range(3):
            for ax,bx,hx,px,mx in X[sx]:
                for ay,by,hy,py,my in Y[2-sx]:
                    h = hx&hy
                    if not h or h&(h-1):
                        continue
                    j = h.bit_length()-1
                    m = ax+by
                    if m not in dom[j]:
                        continue
                    ismix = bool(ax and ay)
                    if m in (mixed if ismix else options)[j]:
                        continue
                    p,q = (mx,my) if ismix else (px,py)
                    if p and q and all_partners(p,rt,rh,sx,bool(ax),bool(ay)) & q:
                        options[j].add(m)
                        if ismix:
                            mixed[j].add(m)
        hist[tag,sum(map(bool,options))] += 1
        if fits(options):
            after[tag] += 1
            r = [j for j,D in enumerate(mixed)
                 if D and fits(options[:j]+[D]+options[j+1:])]
            rootcounts[tag] += len(r)
            if r:
                survivors.append((tag,mark,E,r,[sorted(D) for D in options]))

counts,before,after,rootcounts,hist = (Counter() for _ in range(5))
survivors = []
for a,b,c in combinations_with_replacement(range(1,10),3):
    if a+b+c != 15:
        continue
    for i,A in enumerate(parts[a]):
        for j,B in enumerate(parts[b]):
            if a == b and i > j:
                continue
            for t,C in enumerate(parts[c]):
                if b != c or j <= t:
                    forest((A,B,C))
print("forests:",counts["forests"])
assert [before[t] for t in [(0,0),(1,0),(0,1),(1,1)]] == [47,13,0,7], before
for tag in product(range(2),repeat=2):
    print("gate repeats",tag,"coarse",before[tag],"individually feasible edge histogram",
          {j:hist[tag,j] for j in range(13) if hist[tag,j]},
          "fits joint line budgets",after[tag],"mixed roots",rootcounts[tag])
print("surviving forest/gate pairs with mixed root:",len(survivors))
for row in survivors[:5]:
    print("survivor:",row)
```
