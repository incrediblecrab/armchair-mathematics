```python
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations
from time import monotonic

P = tuple(range(13))
Q = (12,2,10,3,4,1,11,5,8,0,7,9,6)
U = ((34,32,31,26,21,19,17,15,13,8,3,2,0),
     (36,34,32,29,26,24,18,12,10,7,4,2,0))
PATH = [(1,7),(2,7),(1,8),(2,8),(1,2),(1,3),(2,1),(1,1),(2,3),(1,7)]

def swapped(r,i,j):
    s = r[i]
    p = s[:j]+s[j:j+2][::-1]+s[j+2:]
    return (p,r[1]) if i==0 else (r[0],p)

def plain_bundle(r,i):
    left = set(r[0])
    out = set()
    for t in range(len(r[0])):
        x = next(x for x in r[t%2] if x in left)
        left.remove(x)
        if t%2==i:
            out.add(x)
    return out

values = [dict(zip(p,u)) for p,u in zip((P,Q),U)]
def exact_menu(r,i):
    reports = [r]+[swapped(r,i,j) for j in range(len(P)-1)]
    bundles = [plain_bundle(s,i) for s in reports]
    scores = [sum(values[i][x] for x in b) for b in bundles]
    return reports,bundles,scores

r = (P,Q)
prefix = [r]
for t,(a,c) in enumerate(PATH,1):
    i = a-1
    reports,bundles,scores = exact_menu(r,i)
    best = [j for j,s in enumerate(scores) if s==max(scores)]
    assert c in best and scores[c]>scores[0]
    differences = [(j,sorted(bundles[c]-bundles[j]),sorted(bundles[j]-bundles[c]))
                   for j in best if bundles[j]!=bundles[c]]
    print("step,agent,cut,stay,best,best_cuts,tied_differences",t,a,c,scores[0],scores[c],best,differences)
    r = reports[c]
    prefix.append(r)
assert len(set(prefix))==11

def dag_info(graph):
    n = len(graph)
    ind = [0]*n
    for es in graph:
        for v in es:
            ind[v] += 1
    q = deque(j for j in range(n) if ind[j]==0)
    depth = [0]*n
    done = 0
    while q:
        u = q.popleft()
        done += 1
        for v in graph[u]:
            depth[v] = max(depth[v],1+depth[u])
            ind[v] -= 1
            if ind[v]==0:
                q.append(v)
    return (n,sum(map(len,graph)),sum(not es for es in graph),
            max(depth) if done==n else None)

for start,label in [(prefix[0],"truth"),(prefix[-1],"after_two_oppositions")]:
    states = [start]
    ids = {start:0}
    graph = []
    for r in states:
        es = []
        for i in (0,1):
            rs,bs,sc = exact_menu(r,i)
            best = max(sc)
            if best>sc[0]:
                for s,v in zip(rs,sc):
                    if v==best:
                        if s not in ids:
                            ids[s] = len(states)
                            states.append(s)
                        es.append(ids[s])
        graph.append(es)
    print("fixed_utility",label,"V,E,sinks,longest",dag_info(graph),
          "earlier_prefix_states_reachable",sum(s in ids for s in prefix[:-1]) if start!=prefix[0] else None)

# Whole-face test for the witness and two-item lifts. No fixed utility values:
# u1(2)-u1(3) = u1(3)-u1(4) = u1(8)-u1(9); u2 arbitrary consistent.
def upper_graph(p,q):
    p,q = bytes(p),bytes(q)
    m = len(p)
    full = (1<<m)-1
    bits = tuple(1<<j for j in range(m))
    tops = []
    for s in (p,q):
        pref = 0
        row = []
        for x in s[:-1]:
            pref |= bits[x]
            row.append(pref)
        tops.append(row)
    groups = [tuple(range(p.index(x),p.index(y))) for x,y in [(2,3),(3,4),(8,9)]]
    constrained = set().union(*groups)
    free = [tuple(mask for j,mask in enumerate(tops[0]) if j not in constrained),tuple(tops[1])]
    grouped = [tuple(tops[0][j] for j in g) for g in groups]
    @lru_cache(None)
    def possible(i,plus,minus):
        def d(mask):
            return (plus&mask).bit_count()-(minus&mask).bit_count()
        if any(d(mask)>0 for mask in free[i]):
            return True
        # The positive gaps in each of the three intervals have the same sum T.
        # Per unit T the supremum is the sum of the three maximum coefficients.
        return i==0 and sum(max(map(d,g)) for g in grouped)>0
    @lru_cache(None)
    def alloc(p,q):
        x=y=used=b2=0
        for _ in range(m//2):
            while used&bits[p[x]]:
                x+=1
            used |= bits[p[x]]
            x+=1
            while used&bits[q[y]]:
                y+=1
            z=bits[q[y]]
            used |= z
            b2 |= z
            y+=1
        return full^b2
    @lru_cache(None)
    def cuts(s):
        return tuple(s[:j]+s[j:j+2][::-1]+s[j+2:] for j in range(m-1))
    states = [(p,q)]
    ids = {(p,q):0}
    graph = []
    for r in states:
        base = alloc(*r)
        es = []
        for i in (0,1):
            own = full^base if i else base
            for j,s in enumerate(cuts(r[i])):
                # At the first different pick, the mover must originally take
                # the upper endpoint; otherwise this cut changes nothing.
                if not own&bits[r[i][j]]:
                    continue
                nxt = (r[0],s) if i else (s,r[1])
                after = alloc(*nxt)
                if base==after:
                    continue
                plus,minus = after&~base,base&~after
                if i:
                    plus,minus = minus,plus
                if possible(i,plus,minus):
                    if nxt not in ids:
                        ids[nxt] = len(states)
                        states.append(nxt)
                    es.append(ids[nxt])
        graph.append(es)
    return dag_info(graph)

print("whole_face_upper_graph_seed V,E,sinks,longest",upper_graph(P,Q),flush=True)

def lift(order,pos13,pos14):
    it = iter(order)
    return tuple(13 if j==pos13 else 14 if j==pos14 else next(it) for j in range(15))

start_time = monotonic()
total = Counter()
cyclic = []
for slot in range(7):
    p = lift(P,slot,14-slot)
    block = Counter()
    longest = 0
    for h,l in permutations(range(15),2):
        q = lift(Q,h,l)
        n,e,s,depth = upper_graph(p,q)
        block.update(instances=1,profiles=n,edges=e,sinks=s,cyclic=int(depth is None))
        if depth is None:
            cyclic.append((slot,h,l,n,e))
        else:
            longest = max(longest,depth)
    print("whole_face_lifts",slot,dict(block),"max_DAG_length",longest,"seconds",round(monotonic()-start_time,1),flush=True)
    total.update(block)
print("lift_totals",dict(total),"cyclic_upper_graph_candidates",cyclic[:20],flush=True)
```
