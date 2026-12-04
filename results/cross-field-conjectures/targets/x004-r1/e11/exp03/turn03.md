```python
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from random import Random

# Follow up the two-opposition signal on the powers-of-three control:
# can both required equalities occur without any accidental score collision?
def switched(p, j):
    return p[:j] + p[j:j+2][::-1] + p[j+2:]

def certificate(truth, values, path, repeat=None):
    m = len(truth[0])
    r = truth
    seen = [r]
    rows = []
    signs = [set(), set()]
    for i,c in path:
        bids = [r[i]] + [switched(r[i], j) for j in range(m-1)]
        bundles, scores = [], []
        for p in bids:
            s = (r[0],p) if i else (p,r[1])
            remaining = set(range(m))
            own = set()
            for t in range(m):
                x = next(x for x in s[t%2] if x in remaining)
                remaining.remove(x)
                if t%2 == i:
                    own.add(x)
            bundles.append(own)
            scores.append(sum(v for x,v in zip(truth[i],values) if x in own))
        high = max(scores)
        best = [j for j in range(m) if scores[j]==high]
        assert c in best and high>scores[0]
        differences = []
        for j in best:
            if bundles[j] != bundles[c]:
                d = tuple(int(x in bundles[c])-int(x in bundles[j]) for x in truth[i])
                assert d == d[::-1] and sum(d)==0
                signs[i].add(d)
                differences.append((j,d))
        rows.append((i+1,c,scores[0],high,best,differences))
        r = (r[0],bids[c]) if i else (bids[c],r[1])
        seen.append(r)
    if repeat is not None:
        assert seen[-1]==seen[repeat]
    opposed = [[d for d in sorted(s) if d>tuple(-x for x in d)
                and tuple(-x for x in d) in s] for s in signs]
    return dict(truth=[list(p) for p in truth], values_by_rank_both=values,
                rows_agent_cut_stay_max_bestcuts_differences=rows,
                opposed_by_mover=opposed, repeat_of=repeat,
                distinct_profiles_on_path=len(set(seen)))

def make_test(m):
    identity = bytes(range(m))
    bits = tuple(1<<j for j in range(m))
    full = (1<<m)-1
    k = m//2
    a = [3**j for j in reversed(range(k))]
    values = tuple(a[0]+x for x in a)+(a[0],)+tuple(a[0]-x for x in reversed(a))
    val = [0]*(1<<m)
    for b in range(1,1<<m):
        z = b&-b
        val[b] = val[b^z] + values[z.bit_length()-1]
    @lru_cache(12000)
    def neighbors(p):
        return tuple(switched(p,j) for j in range(m-1))
    def run(q):
        truth = (identity,q)
        rankbits = [0]*m
        for j,x in enumerate(q):
            rankbits[x] = bits[j]
        @lru_cache(None)
        def mask2(b):
            if not b:
                return 0
            z = b&-b
            return mask2(b^z) | rankbits[z.bit_length()-1]
        @lru_cache(None)
        def rr(p,q):
            x = y = taken = b = 0
            for _ in range(k):
                while taken&bits[p[x]]:
                    x += 1
                taken |= bits[p[x]]
                x += 1
                while taken&bits[q[y]]:
                    y += 1
                z = bits[q[y]]
                y += 1
                taken |= z
                b |= z
            return b
        axes = [{},{}]
        states = [truth]
        ids = {truth:0}
        graph = []
        ntie = 0
        for r in states:
            es = []
            b2 = rr(*r)
            for i in (0,1):
                own = b2 if i else full^b2
                stay = val[mask2(own) if i else own]
                high = stay
                best = []
                for j,p in enumerate(neighbors(r[i])):
                    # If the swap first changes a pick, the original upper
                    # endpoint is picked by the mover in the original run.
                    if not own&bits[r[i][j]]:
                        continue
                    s = (r[0],p) if i else (p,r[1])
                    z = rr(*s)
                    if z==b2:
                        continue
                    b = mask2(z) if i else full^z
                    score = val[b]
                    if score>high:
                        best = []
                        high = score
                    if score==high and score>stay:
                        best.append((s,j+1,b))
                distinct = {b for _,_,b in best}
                ntie += len(distinct)>1
                for s,c,b in best:
                    h = 0
                    for other in distinct-{b}:
                        plus,minus = b&~other,other&~b
                        key = (min(plus,minus), max(plus,minus))
                        t = axes[i].setdefault(key,len(axes[i]))
                        h |= 1<<(2*t+int(plus>minus))
                    if s not in ids:
                        ids[s] = len(states)
                        states.append(s)
                    es.append((ids[s],i,c,h))
            graph.append(es)
        n = len(graph)
        ind = [0]*n
        for es in graph:
            for v,*_ in es:
                ind[v] += 1
        order = []
        queue = deque(j for j in range(n) if ind[j]==0)
        depth = [0]*n
        while queue:
            u = queue.popleft()
            order.append(u)
            for v,*_ in graph[u]:
                depth[v] = max(depth[v],depth[u]+1)
                ind[v] -= 1
                if ind[v]==0:
                    queue.append(v)
        if len(order)!=n:
            active, visited = {0:0}, {0}
            stack = [(0,iter(graph[0]))]
            path = []
            while stack:
                u,itr = stack[-1]
                e = next(itr,None)
                if e is None:
                    del active[u]
                    stack.pop()
                    if path:
                        path.pop()
                    continue
                v,i,c,_ = e
                if v in active:
                    print("CYCLE",certificate(truth,values,path+[(i,c)],active[v]),flush=True)
                    raise SystemExit
                if v not in visited:
                    visited.add(v)
                    path.append((i,c))
                    active[v] = len(path)
                    stack.append((v,iter(graph[v])))
            raise AssertionError
        max_axes = max_opp = 0
        witness = None
        for mover in (0,1):
            if not axes[mover]:
                continue
            even = sum(1<<(2*j) for j in range(len(axes[mover])))
            histories = [{} for _ in graph]
            histories[0][0] = ()
            for u in order:
                for v,i,c,z in graph[u]:
                    dest = histories[v]
                    for old,path in histories[u].items():
                        new = old | (z if i==mover else 0)
                        if any(h&new==new for h in dest):
                            continue
                        for h in list(dest):
                            if h&new==h:
                                del dest[h]
                        steps = path+((i,c),)
                        dest[new] = steps
                        max_axes = max(max_axes,((new | (new>>1)) & even).bit_count())
                        opp = (new & (new>>1) & even).bit_count()
                        max_opp = max(max_opp,opp)
                        if opp>=2 and (witness is None or len(steps)<len(witness)):
                            witness = steps
                histories[u].clear()
        rr.cache_clear()
        mask2.cache_clear()
        result = (max_opp,max_axes,ntie,max(depth))
        counts = Counter(instances=1,profiles=n,edges=sum(map(len,graph)),tie_menus=ntie,
                         has_tie=int(ntie>0),has_opposition=int(max_opp>0),
                         two_axes=int(max_axes>=2),double_opposition=int(max_opp>=2))
        return result,counts,witness
    return run,identity,values

for m in (13,15):
    run,identity,values = make_test(m)
    rng = Random(315000+m)
    chooser = Random(315300+m)
    seen = set()
    population = {}
    witness = None
    def trial(q,stats):
        global witness
        seen.add(q)
        score,counts,path = run(q)
        stats.update(counts)
        if score[0] or score[1]>=2:
            population[q] = score
        if path and (witness is None or len(path)<len(witness[1])):
            witness = q,path
    base = Counter()
    while len(seen)<1024:
        q = bytes(rng.sample(range(m),m))
        if q not in seen:
            trial(q,base)
    print("control_baseline",m,dict(base),flush=True)
    expanded = set()
    for generation in range(1,5):
        candidates = [q for q in population if q not in expanded]
        chooser.shuffle(candidates)
        candidates.sort(key=lambda q:(population[q][0]+population[q][1],
                                      population[q][0],population[q][2],
                                      population[q][3]),reverse=True)
        # Exploit the richest histories but also explore distinct seeds.
        seeds = candidates[:6]
        rest = candidates[6:]
        seeds += chooser.sample(rest,min(6,len(rest)))
        if not seeds:
            break
        counts = Counter()
        for q in seeds:
            expanded.add(q)
            for j,h in combinations(range(m),2):
                new = bytearray(q)
                new[j],new[h] = new[h],new[j]
                new = bytes(new)
                if new not in seen:
                    trial(new,counts)
        print("control_targeted",m,generation,"expanded",len(seeds),dict(counts),flush=True)
        if witness:
            break
    if witness:
        q,path = witness
        cert = certificate((identity,q),values,path)
        assert max(map(len,cert["opposed_by_mover"]))>=2
        print("MIRROR_ONLY_DOUBLE_OPPOSITION",m,cert,flush=True)
    else:
        print("no_mirror_only_double_opposition",m,"unique_truths",len(seen),flush=True)
```
