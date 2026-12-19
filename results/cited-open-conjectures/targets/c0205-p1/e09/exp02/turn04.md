```python
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

# Resolve the pilot profile m=11, r=s=6 (high vertices on each side).
# H = high-high, Q = cubic-cubic. H is a forest, so h <= 11.
# Counting degrees on either side gives h >= 24-(15-q) = 9+q.
# A critical H edge has a sole-crossing rectangle X x Y, |X|+|Y|=10,
# with nonempty cubic parts U of X and W of Y (contract a perfect matching
# avoiding the edge, then apply Lemma 2.4). Write P,Z for the high parts.
# Hall on U,W gives
# |U|+2 <= 6-|Z|+|N_Q(U)|,  |W|+2 <= 6-|P|+|N_Q(W)|.
# The two Q edge groups are disjoint, hence q >= 2. Thus q=2, h=11,
# H is a tree, all high degrees in the brace are 4, and BOTH inequalities
# are equalities. P and Z are exactly the high nonneighbors of W and U.
# This lets us pair cross-block completions by bitset intersection.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def trans(rows, width):
    out = [0]*width
    for i, row in enumerate(rows):
        for j in bits(row):
            out[j] |= 1 << i
    return tuple(out)

def unions(rows):
    a = [0]*(1 << len(rows))
    for s in range(1,len(a)):
        b = s & -s
        a[s] = a[s^b] | rows[b.bit_length()-1]
    return a

def hall(rows, k=2):
    n = len(rows)
    return all(not 1 <= s.bit_count() <= n-k or v.bit_count() >= s.bit_count()+k
               for s,v in enumerate(unions(rows)))

def nu(rows):
    own = [-1]*len(rows)
    def aug(i,seen):
        for j in bits(rows[i]):
            if j in seen:
                continue
            seen.add(j)
            if own[j] == -1 or aug(own[j],seen):
                own[j] = i
                return True
        return False
    return sum(aug(i,set()) for i in range(len(rows)))

def trees():
    seen = set()
    for g in nx.nonisomorphic_trees(12):
        if max(dict(g.degree()).values()) > 4:
            continue
        a,b = nx.bipartite.sets(g)
        if len(a) != 6:
            continue
        def rooted(i,p):
            return "("+"".join(sorted(rooted(j,i) for j in g[i] if j!=p))+")"
        for hi,hj in ((a,b),(b,a)):
            key = min(rooted(i,-1) for i in hi)
            if key in seen:
                continue
            seen.add(key)
            I,J = [sorted(side,key=lambda i:(-g.degree(i),i)) for side in (hi,hj)]
            yield tuple(sum(1<<j for j,v in enumerate(J) if g.has_edge(i,v)) for i in I)

@lru_cache(None)
def completions(Q,degs):
    # Rows are the five cubic vertices; columns are six high vertices.
    # Permute identical Q rows freely, independently on each side.
    qn = unions(Q)
    rem = [4-d for d in degs]
    options = [[v for v in range(64) if v.bit_count()==3-q.bit_count()] for q in Q]
    rows = []
    groups = defaultdict(list)
    def visit(i):
        if i==5:
            adj = unions(rows)
            sig = []
            for u in range(1,32):
                slack = adj[u].bit_count()+qn[u].bit_count()-u.bit_count()-2
                if slack < 0:
                    return
                if slack == 0:
                    sig.append((u,63^adj[u]))
            groups[tuple(sig)].append(tuple(rows))
            return
        need = sum(1<<j for j in range(6) if rem[j]==5-i)
        can = sum(1<<j for j in range(6) if rem[j]>0)
        prev = max((rows[t] for t in range(i) if Q[t]==Q[i]),default=0)
        for v in options[i]:
            if v<prev or v&~can or need&~v:
                continue
            for j in bits(v):
                rem[j]-=1
            rows.append(v)
            visit(i+1)
            rows.pop()
            for j in bits(v):
                rem[j]+=1
    visit(0)
    return tuple(groups.items())

@lru_cache(None)
def leftindex(Q,degs):
    groups = completions(Q,degs)
    by = defaultdict(int)
    for i,(sig,_) in enumerate(groups):
        for u,z in sig:
            if z:
                by[u,z] |= 1<<i
    return groups,by

def sweep(H,Q,stats,hits):
    drow = tuple(x.bit_count() for x in H)
    HT = trans(H,6)
    dcol = tuple(x.bit_count() for x in HT)
    QT = trans(Q,5)
    Ls,ix = leftindex(Q,dcol)
    Ks = completions(QT,drow)
    stats["tree/Q cases"] += 1
    stats["cross-block signature pairs"] += len(Ks)*len(Ls)
    if not Ls or not Ks:
        return
    qn = unions(Q)
    hu = unions(H)
    edgeid = {(i,j):t for t,(i,j) in enumerate((i,j) for i,v in enumerate(H) for j in bits(v))}
    # For each (W,P), accumulate all left signatures that can witness e.
    rightkeys = {key for sig,_ in Ks for key in sig if key[1]}
    lookup = {}
    for w,p in rightkeys:
        poss = [0]*11
        for (u,z),mask in ix.items():
            if qn[u]&w or u.bit_count()+z.bit_count()+p.bit_count()+w.bit_count()!=10:
                continue
            cross = hu[p]&z
            if cross.bit_count()!=1:
                continue
            j = cross.bit_length()-1
            headsources = HT[j]&p
            if headsources.bit_count()==1:
                e = edgeid[headsources.bit_length()-1,j]
                poss[e] |= mask
        lookup[w,p] = [(e,v) for e,v in enumerate(poss) if v]
    allL = (1<<len(Ls))-1
    best = 0
    for sig,Kgroup in Ks:
        acc = [0]*11
        for key in sig:
            for e,v in lookup.get(key,()):
                acc[e] |= v
        upper = sum(bool(v) for v in acc)
        best = max(best,upper)
        if upper<11:
            continue
        both = allL
        for v in acc:
            both &= v
        stats["all-edge signature pairs"] += both.bit_count()
        for li in bits(both):
            for K in Kgroup:
                mixed = trans(K,6)
                for L in Ls[li][1]:
                    g = tuple(H[i] | mixed[i]<<6 for i in range(6)) + tuple(
                        L[i] | Q[i]<<6 for i in range(5))
                    stats["full Hall tests"] += 1
                    if not hall(g):
                        continue
                    F = g[:6]+tuple(x&63 for x in g[6:])
                    v = nu(F)
                    stats["minimal seeds nu="+str(v)] += 1
                    if v>=10 and g not in hits:
                        assert v==10
                        for i,row in enumerate(g):
                            for j in bits(row):
                                tmp=list(g)
                                tmp[i]^=1<<j
                                assert not hall(tmp)
                        print("PASS",g,flush=True)
                        hits.append(g)
                        if len(hits)==2:
                            return
    stats["best per-tree one-block upper="+str(best)] += 1

Hs = list(trees())
print("oriented balanced subquartic trees",len(Hs),flush=True)
hits = []
# The third Q type (common column) is the transpose of common row.
for name,Q in [("two independent edges",(1,2,0,0,0)),("shared cubic row",(3,0,0,0,0))]:
    stats = Counter()
    for H in Hs:
        sweep(H,Q,stats,hits)
        if len(hits)==2:
            break
    print(name,dict(sorted(stats.items())),flush=True)
    if len(hits)==2:
        break
print("passing seeds",hits,flush=True)
```
