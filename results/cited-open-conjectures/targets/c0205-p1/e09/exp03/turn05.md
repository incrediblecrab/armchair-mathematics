```python
from collections import Counter
from itertools import combinations, permutations

seeds = {
    16: (8264,2564,49176,8321,49188,4232,7425,8232,1601,18434,4418,530,416,1184,40980,2562),
    17: (24644,545,50184,10496,70016,642,1154,98,70160,32928,51201,12296,65810,2072,1093,548,10248),
}

def ids(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def transpose(a):
    b = [0]*len(a)
    for u,row in enumerate(a):
        for v in ids(row):
            b[v] |= 1<<u
    return b

def reach(a,u,live):
    seen = todo = 1<<u
    while todo and seen != live:
        t = todo & -todo
        new = a[t.bit_length()-1] & live & ~seen
        todo = (todo ^ t) | new
        seen |= new
    return seen

def checks(a,b,live):
    for k in range(3):
        for ss in combinations(ids(live),k):
            s = sum(1<<x for x in ss)
            l = live ^ s
            root = (l & -l).bit_length()-1
            yield s,l,reach(a,root,l),reach(b,root,l)

def cut(a,b,u,v,live):
    # The arc is absent. Any separator must hit the interior of each
    # surviving path; at most two internal vertices may be selected.
    if a[u].bit_count() <= 2:
        return a[u]
    if b[v].bit_count() <= 2:
        return b[v]
    mandatory = a[u] & b[v]
    if mandatory.bit_count()>2:
        return None
    def branch(s):
        layers = [1<<u]
        seen = layers[0]
        while not layers[-1] & (1<<v):
            nxt = 0
            for z in ids(layers[-1]):
                nxt |= a[z]
            nxt &= live & ~(seen|s)
            if not nxt:
                return s
            seen |= nxt
            layers.append(nxt)
        if s.bit_count()==2:
            return None
        w = v
        for layer in reversed(layers[1:-1]):
            z = b[w] & layer
            t = z & -z
            assert t
            ans = branch(s | t)
            if ans is not None:
                return ans
            w = t.bit_length()-1
        return None
    return branch(mandatory)

def arc_cut(a,b,e,live):
    u,v = e
    a[u] ^= 1<<v
    b[v] ^= 1<<u
    s = cut(a,b,u,v,live)
    a[u] |= 1<<v
    b[v] |= 1<<u
    return s

def local_parents(seed):
    # Unlike a degree-preserving switch, one extra arc can move slack
    # to a (3,3) vertex. Exhaust every inclusion-minimal strong-3 parent
    # contained in seed+f, retaining f and having at most four doubles.
    n = len(seed)
    full = (1<<n)-1
    a,b = list(seed),transpose(seed)
    es = [(u,v) for u in range(n) for v in ids(a[u])]
    assert all(l==p==q for _,l,p,q in checks(a,b,full))
    base = {}
    for u,v in es:
        s = arc_cut(a,b,(u,v),full)
        assert s is not None
        a[u] ^= 1<<v
        r = reach(a,u,full^s)
        a[u] |= 1<<v
        assert not (r|s) & (1<<v)
        base[u,v] = r, full ^ (r|s)
    for w in range(n):
        for z in range(n):
            if w==z or seed[w] & (1<<z):
                continue
            a[w] |= 1<<z
            b[z] |= 1<<w
            pool = [j for j,e in enumerate(es)
                    if base[e][0] & (1<<w) and base[e][1] & (1<<z)]
            def descend(pool,removed):
                xs = tuple(u for u in range(n) if a[u].bit_count()==b[u].bit_count()==3)
                if len(xs)>4:
                    return  # A further strong deletion cannot repair a double.
                free = [j for j in pool if arc_cut(a,b,es[j],full) is None]
                if not free and removed:
                    # Removing f now gives a strict subgraph of the minimal seed.
                    yield tuple(a),xs,(w,z),tuple(es[j] for j in removed)
                for j in free:
                    if removed and j <= removed[-1]:
                        continue
                    u,v = es[j]
                    a[u] ^= 1<<v
                    b[v] ^= 1<<u
                    yield from descend([h for h in free if h!=j],removed+(j,))
                    a[u] |= 1<<v
                    b[v] |= 1<<u
            yield from descend(pool,())
            a[w] ^= 1<<z
            b[z] ^= 1<<w
    assert tuple(a)==seed

def leaves(a,b,xs,path=()):
    if not xs:
        yield tuple(a),path
        return
    x = xs[0]
    P = tuple(ids(b[x]))
    assert len(P)==a[x].bit_count()==3
    for Q in permutations(ids(a[x])):
        pairs = tuple(zip(P,Q))
        if any(u==v or a[u] & (1<<v) for u,v in pairs):
            continue
        aa = [row & ~(1<<x) for row in a]
        bb = [row & ~(1<<x) for row in b]
        aa[x] = bb[x] = 0
        for u,v in pairs:
            aa[u] |= 1<<v
            bb[v] |= 1<<u
        yield from leaves(aa,bb,xs[1:],path+((x,pairs),))

def score(a,b,xs,batch):
    # For every partition R,S,Y with |S|=2, count zero or one
    # crossing arc in parallel across histories. A smaller separator
    # can be padded to size two while avoiding the separated endpoints.
    keep = [u for u in range(len(a)) if u not in xs]
    index = {u:j for j,u in enumerate(keep)}
    live = sum(1<<u for u in keep)
    full = (1<<len(keep))-1
    allhist = (1<<len(batch))-1
    old = [sum(1<<index[v] for v in ids(a[u]&live)) for u in keep]
    adds = [{} for u in keep]
    for k,(rows,_) in enumerate(batch):
        for j,u in enumerate(keep):
            for v in ids(rows[u] & ~a[u]):
                h = index[v]
                adds[j][h] = adds[j].get(h,0) | (1<<k)
    present,critical = {},{}
    for j,u in enumerate(keep):
        for h in set(ids(old[j])) | adds[j].keys():
            v = keep[h]
            if a[u].bit_count()==3 or b[v].bit_count()==3:
                continue
            if old[j] & (1<<h):
                s = arc_cut(a,b,(u,v),(1<<len(a))-1)
                assert s is not None
                if not s & ~live:
                    continue
            present[j,h] = adds[j].get(h,allhist)
            critical[j,h] = 0
    unions = [0]*(full+1)
    strong = allhist
    for r in range(1,full):
        t = r & -r
        unions[r] = unions[r^t] | old[t.bit_length()-1]
        outside = full ^ r
        border = outside & unions[r]
        if outside.bit_count()<3 or border.bit_count()>3:
            continue
        tails = tuple(ids(r))
        possible = [(j,h,z) for j in tails for h,z in adds[j].items() if outside & (1<<h)]
        for p,q in combinations(ids(outside),2):
            y = outside ^ ((1<<p)|(1<<q))
            cross = border & y
            if cross & (cross-1):
                continue
            if cross:
                h = cross.bit_length()-1
                sources = [j for j in tails if old[j] & cross]
                if len(sources)!=1 or (sources[0],h) not in present:
                    continue
                hit = 0
                for _,v,z in possible:
                    if y & (1<<v):
                        hit |= z
                critical[sources[0],h] |= allhist ^ hit
            else:
                hit = twice = 0
                for _,v,z in possible:
                    if y & (1<<v):
                        twice |= hit & z
                        hit |= z
                strong &= hit
                if not strong:
                    return 0,{}
                once = hit & ~twice
                if once:
                    for j,h,z in possible:
                        if y & (1<<h) and (j,h) in present:
                            critical[j,h] |= once & z
    rem = {(keep[j],keep[h]): strong & z & ~critical[j,h] for (j,h),z in present.items()}
    return strong,{e:z for e,z in rem.items() if z}

def sweep(n,seed):
    full = (1<<n)-1
    parent_hist,legal,survivors,scores = Counter(),Counter(),Counter(),Counter()
    best,example = None,None
    for rows,xs,f,dropped in local_parents(seed):
        a,b = list(rows),transpose(rows)
        parent_hist[len(xs),len(dropped)] += 1
        batch = list(leaves(a,b,xs))
        legal[len(xs)] += len(batch)
        if not batch:
            continue
        good,rem = score(a,b,xs,batch)
        survivors[len(xs)] += good.bit_count()
        for k in ids(good):
            by,inh = [],[]
            for (u,v),z in rem.items():
                if z & (1<<k):
                    (inh if a[u] & (1<<v) else by).append((u,v))
            total = len(by)+len(inh)
            scores[len(xs),len(by),len(inh)] += 1
            if best is not None and total>=best:
                continue
            final,path = batch[k]
            aa,bb = list(final),transpose(final)
            left = full ^ sum(1<<x for x in xs)
            ch = list(checks(aa,bb,left))
            assert all(l==p==q for _,l,p,q in ch)
            deg = [(u,bb[u].bit_count(),aa[u].bit_count()) for u in ids(left)]
            assert all((di,do)==(b[u].bit_count(),a[u].bit_count())!=(3,3) for u,di,do in deg)
            assert all(l==p==q for _,l,p,q in checks(a,b,full))
            assert all(arc_cut(a,b,(u,v),full) is not None for u in range(n) for v in ids(a[u]))
            actual,cert = [],[]
            for u in ids(left):
                for v in ids(aa[u]):
                    aa[u] ^= 1<<v
                    bb[v] ^= 1<<u
                    fail = next(((s,l) for s,l,p,q in checks(aa,bb,left) if l!=p or l!=q),None)
                    if fail is None:
                        actual.append((u,v))
                    else:
                        s,l = fail
                        r = reach(aa,u,l)
                        assert not s & ((1<<u)|(1<<v)) and not r & (1<<v)
                        cert.append((u,v,s,r))
                    aa[u] |= 1<<v
                    bb[v] |= 1<<u
            assert set(actual)==set(by+inh)
            best = total
            example = dict(added=f,dropped=dropped,parent=rows,splits=path,final=final,
                           degrees_u_in_out=deg,passed_by_size=tuple(sum(s.bit_count()==k
                           for s,*_ in ch) for k in range(3)),bypass=sorted(by),inherited=sorted(inh))
            if best==0:
                example.update(deletions_S_left_forward_reverse=ch,witnesses_u_v_S_R=cert)
    print("order",n,"minimal_neighbors_by_(doubles,dropped)",sorted(parent_hist.items()),
          "legal_by_doubles",sorted(legal.items()),"strong_by_doubles",sorted(survivors.items()),
          "score_hist_(doubles,bypass,inherited)",sorted(scores.items()),flush=True)
    print("minimum",best,"first_minimizer",example,flush=True)

for n,seed in seeds.items():
    sweep(n,seed)
```
