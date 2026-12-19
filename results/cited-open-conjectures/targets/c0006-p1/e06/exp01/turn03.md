```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

# Independent census: choose all exception profiles first, then realize their
# margins by multisets of masks, never by permutations of ordinary vertices.
def skeletons(q):
    sym = [tuple((r+s*i)%5 for i in range(5)) for r in range(5) for s in (-1,1)]
    for h in product(range(3), repeat=5):
        D = sum(h)
        if not q <= D <= min(2*q,5) or D+4*max(h)>10:
            continue
        for p0 in combinations_with_replacement(range(5), 2*q-D):
            p = p0+(-1,)*(D-q)
            a = tuple(p.count(i) for i in range(5))
            if any((tuple(h[i] for i in t),tuple(a[i] for i in t)) < (h,a) for t in sym):
                continue
            n = tuple(5-q+sum(h[j]+a[j] for j in ((i-2)%5,(i+2)%5)) for i in range(5))
            d0 = sum(v*w for v,w in zip(h,n))
            if min(n)>0 and d0<=10:
                assert sum(n)+q==25
                assert all(n[i-1]+n[(i+1)%5]+a[i]==10-h[i] for i in range(5))
                yield h,p,a,n,d0

@lru_cache(None)
def options(size,anchor,allowed,margins):
    q = len(margins)
    if anchor not in allowed:
        return ()
    goal = tuple(m-((anchor>>e)&1) for e,m in enumerate(margins))
    if min(goal,default=0)<0:
        return ()
    allowed = tuple(m for m in allowed if all(not (m>>e&1) or goal[e] for e in range(q)))
    ans = []
    def rec(k,left,lo,word):
        if not k:
            if not any(left):
                ans.append((anchor,)+word)
            return
        for ix in range(lo,len(allowed)):
            m = allowed[ix]
            r = tuple(v-(m>>e&1) for e,v in enumerate(left))
            if all(0<=v<k for v in r):
                rec(k-1,r,ix,word+(m,))
    rec(size-1,goal,0,())
    return tuple(ans)

catalog = defaultdict(list)

def check(blocks,E,q,stats):
    kinds = [(i,m) for i,b in enumerate(blocks) for m in b]
    t = len(kinds)
    rows = [0]*25
    for v,w in combinations(range(25),2):
        if w<t:
            i,m = kinds[v]
            j,k = kinds[w]
            red = (i-j)%5 in (1,4) and not (m&k)
        elif v<t:
            red = (kinds[v][1]>>(w-t))&1
        else:
            red = (E[v-t]>>(w-t))&1
        if red:
            rows[v] |= 1<<w
            rows[w] |= 1<<v
    degrees = [r.bit_count() for r in rows]
    assert max(degrees)<=10 and sum(degrees)>=240
    if any(bool(rows[i]>>j&1)==bool(rows[i]&rows[j]) for i,j in combinations(range(25),2)):
        return
    classes = list(dict.fromkeys(rows))
    reps = [rows.index(r) for r in classes]
    weights = tuple(rows.count(r) for r in classes)
    adj = tuple(sum((r>>v&1)<<j for j,v in enumerate(reps)) for r in classes)
    @lru_cache(None)
    def alpha(mask):
        if not mask:
            return 0
        b = mask&-mask
        i = b.bit_length()-1
        return max(alpha(mask^b),weights[i]+alpha((mask^b)&~adj[i]))
    if alpha((1<<len(reps))-1)>10:
        return
    stats["valid encodings"] += 1
    G = nx.Graph()
    for i,w in enumerate(weights):
        G.add_node(i,w=w)
    G.add_edges_from((i,j) for i,j in combinations(range(len(weights)),2) if adj[i]>>j&1)
    key = tuple(sorted((w,adj[i].bit_count()) for i,w in enumerate(weights)))
    if not any(nx.is_isomorphic(G,F,node_match=lambda a,b:a["w"]==b["w"]) for F in catalog[key]):
        catalog[key].append(G)
        stats["new isomorphism types"] += 1
        print("quotient q",q,"weights",weights,"red rows",adj,
              "edges",sum(degrees)//2,"ordinary (type,mask) blocks",blocks,flush=True)

def census(q):
    stats = Counter()
    pairs = tuple(combinations(range(q),2))
    for h,p,a,n,d0 in skeletons(q):
        stats["skeletons"] += 1
        base = sum(n[i]*n[i-1] for i in range(5))
        anchors = [sum(1<<e for e in range(q) if p[e]==i) for i in range(5)]
        for em in range(1<<len(pairs)):
            E = [0]*q
            for b,(e,f) in enumerate(pairs):
                if em>>b&1:
                    E[e] |= 1<<f
                    E[f] |= 1<<e
            if any((E[e]>>f&1) and ((E[e]&E[f]) or p[e]==p[f]>=0) for e,f in pairs):
                continue
            ne = em.bit_count()
            pools = []
            for e in range(q):
                fixed = p[e]
                ue = []
                for i in range(5):
                    if fixed>=0 and (i-fixed)%5 in (1,4):
                        ue.append((0,))
                    else:
                        b = int(i==fixed)
                        ue.append(range(b,n[i]+b))
                good = []
                for u in product(*ue):
                    d = 10-sum(u)-E[e].bit_count()
                    if not 0<=d<=10-d0:
                        continue
                    if any(n[i-1]+n[(i+1)%5]-u[i-1]-u[(i+1)%5]>=10 for i in range(5)):
                        continue
                    if any(i!=fixed and not (u[i-1] or u[(i+1)%5] or (anchors[i]&E[e])) for i in range(5)):
                        continue
                    if sum(u[i]*u[i-1] for i in range(5))>base+10*q-ne-120-d:
                        continue
                    good.append((u,d))
                pools.append(good)
            if not all(pools):
                continue
            for pick in product(*pools):
                U,ds = zip(*pick)
                slack = 10-d0-sum(ds)
                if slack<0:
                    continue
                minloss = sum(max(u[i]*u[i-1] for u in U) for i in range(5))
                if minloss>base+10*q-ne-sum(ds)-120:
                    continue
                stats["joint profiles past edge bound"] += 1
                choices = []
                floorcosts = []
                for i in range(5):
                    allow = []
                    floors = {}
                    for m in range(1<<q):
                        es = [e for e in range(q) if m>>e&1]
                        if any(E[e]&m or (p[e]>=0 and (i-p[e])%5 in (1,4)) for e in es):
                            continue
                        # Deficit beyond anchor h[i] equals a[i]+blocked-|m|.
                        # Each neighboring type loses the union, not the sum,
                        # of its selected columns for exceptions in m.
                        low = a[i]-len(es)+sum(max((U[e][j] for e in es),default=0)
                                                for j in ((i-1)%5,(i+1)%5))
                        high = a[i]-len(es)+sum(min(n[j],sum(U[e][j] for e in es))
                                                 for j in ((i-1)%5,(i+1)%5))
                        if high>=0 and low<=slack:
                            allow.append(m)
                            floors[m] = max(0,low)
                    opts = options(n[i],anchors[i],tuple(allow),tuple(u[i] for u in U))
                    opts = [b for b in opts if sum(floors[m] for m in b)<=slack]
                    if not opts:
                        break
                    choices.append(opts)
                    floorcosts.append(min(sum(floors[m] for m in b) for b in opts))
                if len(choices)!=5 or sum(floorcosts)>slack:
                    continue
                stats["realizable local profiles"] += 1
                for bs in product(*choices):
                    extra = [a[i]-m.bit_count()+sum(bool(m&v) for j in ((i-1)%5,(i+1)%5) for v in bs[j])
                             for i in range(5) for m in bs[i]]
                    if min(extra)<0 or sum(extra)>slack:
                        continue
                    stats["degree and edge pass"] += 1
                    check(bs,E,q,stats)
    print("q",q,dict(stats),flush=True)

for q in (3,4,5,1,2):
    census(q)
```
