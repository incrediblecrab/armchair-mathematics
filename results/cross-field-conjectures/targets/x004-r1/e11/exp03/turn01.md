```python
from collections import Counter, deque
from functools import cache
from random import Random

def utilities(a):
    C = a[0]
    return tuple(C+x for x in a) + (C,) + tuple(C-x for x in reversed(a))

def swap(p, j):
    return p[:j] + p[j:j+2][::-1] + p[j+2:]

def replay(truth, U, path, repeat=None):
    # Independent replay: item labels start at 0; agents, cuts and true ranks at 1.
    m = len(truth[0])
    V = [dict(zip(p,u)) for p,u in zip(truth,U)]
    def bundle(r,i):
        left = set(range(m))
        b = set()
        for t in range(m):
            x = next(x for x in r[t%2] if x in left)
            left.remove(x)
            if t%2 == i:
                b.add(x)
        return b
    r = truth
    profiles = [r]
    rows = []
    signs = [set(),set()]
    for step,(i,c) in enumerate(path,1):
        bids = [r[i]] + [swap(r[i],j) for j in range(m-1)]
        reports = [(p,r[1]) if i == 0 else (r[0],p) for p in bids]
        B = [bundle(s,i) for s in reports]
        scores = [sum(V[i][x] for x in b) for b in B]
        assert scores[c] == max(scores) and scores[c] > scores[0]
        ties = []
        for j,b in enumerate(B):
            if scores[j] == scores[c] and b != B[c]:
                d = tuple(int(x in B[c])-int(x in b) for x in truth[i])
                assert sum(x*y for x,y in zip(d,U[i])) == 0
                signs[i].add(d)
                ties.append((j,d))
        if ties or repeat is not None:
            rows.append((step,i+1,c,scores,ties))
        r = reports[c]
        profiles.append(r)
    if repeat is not None:
        assert profiles[-1] == profiles[repeat]
    opposed = [[d for d in sorted(s) if d > tuple(-x for x in d)
                and tuple(-x for x in d) in s] for s in signs]
    return dict(truth=[list(p) for p in truth], values_by_rank=U,
                moves=[(i+1,c) for i,c in path], repeat_of=repeat,
                opposed_axes=opposed, rows_step_agent_cut_menu_ties=rows)

def experiment(truth,U):
    m = len(truth[0])
    bits = tuple(1<<j for j in range(m))
    full = (1<<m)-1
    @cache
    def rr(p,q):
        # q's bundle; p receives its complement, including the final odd turn.
        x = y = taken = b = 0
        for _ in range(m//2):
            while taken & bits[p[x]]:
                x += 1
            taken |= bits[p[x]]
            x += 1
            while taken & bits[q[y]]:
                y += 1
            z = bits[q[y]]
            y += 1
            taken |= z
            b |= z
        return b
    @cache
    def rankmask(i,b):
        return sum(bits[j] for j,x in enumerate(truth[i]) if bits[x]&b)
    @cache
    def score(i,b):
        return sum(v for x,v in zip(truth[i],U[i]) if bits[x]&b)
    @cache
    def rev(b):
        return sum(bits[m-1-j] for j in range(m) if bits[j]&b)
    @cache
    def cuts(p):
        return tuple(swap(p,j) for j in range(m-1))

    stats = Counter()
    axes = [{},{}]
    states = [truth]
    ids = {truth:0}
    graph = []
    for r in states:
        b2 = rr(*r)
        edges = []
        for i in (0,1):
            stay = score(i,b2 if i else full^b2)
            menu = []
            for c,p in enumerate(cuts(r[i]),1):
                s = (r[0],p) if i else (p,r[1])
                z = rr(*s)
                b = z if i else full^z
                menu.append((score(i,b),c,s,b))
            high = max(t[0] for t in menu)
            if high <= stay:
                continue
            best = [t for t in menu if t[0] == high]
            distinct = {rankmask(i,t[3]) for t in best}
            if len(distinct)>1:
                stats['distinct_bundle_tie_menus'] += 1
                mirror = all(rev(x&~y)==(x&~y) and rev(y&~x)==(y&~x)
                             for x in distinct for y in distinct)
                stats['mirror_only_tie_menus' if mirror else 'menus_with_incidental_tie'] += 1
            for _,c,s,b in best:
                chosen = rankmask(i,b)
                h = 0
                for other in distinct-{chosen}:
                    plus,minus = chosen&~other, other&~chosen
                    key = (min(plus,minus),max(plus,minus))
                    index = axes[i].setdefault(key,len(axes[i]))
                    h |= 1 << (2*index + int(plus>minus))
                if s not in ids:
                    ids[s] = len(states)
                    states.append(s)
                edges.append((ids[s],i,c,h))
        graph.append(edges)

    n = len(graph)
    indeg = [0]*n
    for es in graph:
        for v,*_ in es:
            indeg[v] += 1
    q = deque(j for j in range(n) if indeg[j]==0)
    order = []
    depth = [0]*n
    while q:
        u = q.popleft()
        order.append(u)
        for v,*_ in graph[u]:
            depth[v] = max(depth[v],depth[u]+1)
            indeg[v] -= 1
            if indeg[v]==0:
                q.append(v)
    if len(order)!=n:
        active = {0:0}
        visited = {0}
        stack = [(0,iter(graph[0]))]
        path = []
        while stack:
            u,it = stack[-1]
            edge = next(it,None)
            if edge is None:
                del active[u]
                stack.pop()
                if path:
                    path.pop()
                continue
            v,i,c,_ = edge
            if v in active:
                print("CYCLE CERTIFICATE",replay(truth,U,path+[(i,c)],active[v]),flush=True)
                raise SystemExit
            if v not in visited:
                visited.add(v)
                path.append((i,c))
                active[v] = len(path)
                stack.append((v,iter(graph[v])))
        raise AssertionError("cycle extraction failed")

    stats.update(instances=1,profiles=n,edges=sum(map(len,graph)),
                 sinks=sum(not es for es in graph),axes_across_movers=sum(map(len,axes)),
                 truths_with_tie=int(any(axes)))
    maxaxes = maxopp = 0
    witness = None
    for mover in (0,1):
        if not axes[mover]:
            continue
        evens = sum(1<<(2*j) for j in range(len(axes[mover])))
        # At a merged vertex keep inclusion-maximal *individual path* histories.
        # A superset can take every continuation of a subset; never union branches.
        hist = [{} for _ in graph]
        hist[0][0] = ()
        for u in order:
            for v,i,c,lab in graph[u]:
                target = hist[v]
                for h,path in hist[u].items():
                    nh = h | (lab if i==mover else 0)
                    if any((nh & old)==nh for old in target):
                        continue
                    for old in list(target):
                        if (old & nh)==old:
                            del target[old]
                    nextpath = path+((i,c),)
                    target[nh] = nextpath
                    maxaxes = max(maxaxes,((nh | (nh>>1)) & evens).bit_count())
                    opp = (nh & (nh>>1) & evens).bit_count()
                    if opp>maxopp or (opp and opp==maxopp and len(nextpath)<len(witness)):
                        maxopp,witness = opp,nextpath
            hist[u].clear()
    stats.update(truths_two_distinct_axes_one_path=int(maxaxes>=2),
                 truths_one_or_more_opposed=int(maxopp>=1),
                 truths_two_or_more_opposed=int(maxopp>=2))
    return stats,(max(depth),maxaxes,maxopp),witness

for m in (13,15):
    k = m//2
    prng,urng = Random(315000+m),Random(315100+m)
    totals = [Counter(),Counter()]
    maxima = [[0,0,0],[0,0,0]]
    examples = [None,None]
    seen = set()
    for trial in range(1024):
        while True:
            p = bytes(prng.sample(range(m),m))
            if p not in seen:
                seen.add(p)
                break
        truth = (bytes(range(m)),p)
        samples = tuple(utilities(sorted(urng.sample(range(1,3*k+1),k),reverse=True))
                        for _ in range(2))
        control = utilities([3**j for j in reversed(range(k))])
        for kind,U in enumerate((samples,(control,control))):
            counts,ms,path = experiment(truth,U)
            totals[kind].update(counts)
            maxima[kind] = list(map(max,zip(maxima[kind],ms)))
            if path:
                key = (ms[2],-len(path))
                if examples[kind] is None or key>examples[kind][0]:
                    cert = replay(truth,U,path)
                    assert max(map(len,cert['opposed_axes'])) == ms[2]
                    examples[kind] = (key,trial,cert)
    for kind,name in enumerate(('sampled','powers_of_three')):
        print(m,name,dict(sorted(totals[kind].items())),
              'max(path_length,axes_one_mover_one_path,opposed_axes_one_mover_one_path)',
              maxima[kind], 'cycles',0,flush=True)
        if examples[kind]:
            print('OPPOSITION WITNESS',examples[kind],flush=True)
```
