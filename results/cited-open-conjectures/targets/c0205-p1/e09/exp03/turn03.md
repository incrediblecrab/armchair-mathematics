```python
from collections import Counter
from itertools import combinations, permutations
from random import Random

def ids(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def reach(a, u, live):
    seen = todo = 1 << u
    while todo and seen != live:
        t = todo & -todo
        new = a[t.bit_length()-1] & live & ~seen
        todo = (todo ^ t) | new
        seen |= new
    return seen

def deletion_tests(a, b, live):
    vs = tuple(ids(live))
    for k in range(3):
        for ss in combinations(vs, k):
            s = sum(1 << x for x in ss)
            left = live ^ s
            root = (left & -left).bit_length()-1
            yield s, left, reach(a, root, left), reach(b, root, left)

def strong(a, b, live):
    return live.bit_count() >= 4 and all(l == f == r for _,l,f,r in deletion_tests(a,b,live))

def cut(a, b, live, u, v):
    # With uv absent, every separator must hit the interior of a surviving path.
    if a[u].bit_count() <= 2:
        return a[u]
    if b[v].bit_count() <= 2:
        return b[v]
    mandatory = a[u] & b[v]
    if mandatory.bit_count() > 2:
        return None
    def branch(s):
        layers = [1 << u]
        seen = layers[0]
        while not layers[-1] & (1 << v):
            nxt = 0
            for w in ids(layers[-1]):
                nxt |= a[w]
            nxt &= live & ~(seen | s)
            if not nxt:
                return s
            seen |= nxt
            layers.append(nxt)
        if s.bit_count() == 2:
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

def certify(a,b,live,old=None):
    old = {} if old is None else old
    cert, rem = {}, []
    for u in ids(live):
        for v in ids(a[u]):
            a[u] ^= 1 << v
            b[v] ^= 1 << u
            s = old.get((u,v))
            if s is None or s & ~live:
                s = cut(a,b,live,u,v)
            if s is None:
                rem.append((u,v))
            else:
                r = reach(a,u,live ^ s)
                assert s.bit_count()==2 and not s & ((1<<u)|(1<<v)) and not r & (1<<v)
                cert[u,v] = s,r
            a[u] |= 1 << v
            b[v] |= 1 << u
    return cert,rem

def priorities(n,i,rng):
    # A directed ring of blocks with three independent arcs across each
    # interface. Such arcs can retain a cut even when all local ports split.
    if i < 16:
        specs = [(3,3,1), (3 if n==16 else 4,4,2)]
        mode = "two_port_blocks"
    elif i < 40:
        sizes = (4,n-11) if i%2==0 else (5,n-12)
        specs = [(3,3,1), *sizes]
        mode = "one_port_block"
    elif i < 56:
        specs = [5,5,n-10]
        mode = "three_compact"
    else:
        specs = [4,4,4,n-12]
        mode = "four_compact"
    ev,od = list(range(0,n,2)),list(range(1,n,2))
    rng.shuffle(ev)
    rng.shuffle(od)
    parts = []
    for spec in specs:
        if isinstance(spec,tuple):
            e,o,t = spec
            E = [ev.pop() for _ in range(e)]
            O = [od.pop() for _ in range(o)]
            parts.append((E,O,t))
        else:
            parts.append(spec)
    pool = ev+od
    rng.shuffle(pool)
    host,reserve = set(),set()
    interfaces = []
    for part in parts:
        if isinstance(part,int):
            G = [pool.pop() for _ in range(part)]
            host.update((u,v) for u in G for v in G if u!=v)
            if i%3:
                entry = sorted(G,key=lambda x:(x%2==0,rng.random()))[:3]
                exit_ = sorted(G,key=lambda x:(x%2==1,rng.random()))[:3]
            else:
                entry,exit_ = rng.sample(G,3),rng.sample(G,3)
            interfaces.append((entry,exit_))
            continue
        E,O,t = part
        T = [pool.pop() for _ in range(t)]
        for G in (E,O):
            host.update((u,v) for u in G for v in G if u!=v)
            if len(G)==4:
                for j in range(3):
                    host.remove((G[j],G[(j+1)%3]))
        interfaces.append((O[:3],E[:3]))
        for j in range(3):
            if t==2 and j<2:
                host.update(((O[j],T[j]),(T[j],E[j])))
            else:
                host.add((O[j],E[j]))
        for G in (E,O):
            labels = rng.sample(G,len(G))
            idx = 0
            for x in T:
                for _ in range(3 if t==1 else 2):
                    w = labels[idx%len(labels)]
                    idx += 1
                    host.add((w,x) if G is E else (x,w))
        for x in T:
            extras = ([(x,y) for y in O] if x%2==0 else [(y,x) for y in E])
            extras = [e for e in extras if e not in host]
            if extras:
                reserve.add(rng.choice(extras))
    assert not pool
    for j,(_,outgoing) in enumerate(interfaces):
        incoming = interfaces[(j+1)%len(parts)][0]
        host.update(zip(outgoing,rng.sample(incoming,3)))
    return mode,host,reserve

def parent(n,i):
    rng = Random(3000*n+i)
    mode,host,reserve = priorities(n,i,rng)
    live = (1<<n)-1
    a = [live ^ (1<<u) for u in range(n)]
    b = a.copy()
    order = [(u,v) for u in range(n) for v in range(n) if u!=v]
    for protect in (True,False):
        rng.shuffle(order)
        order.sort(key=lambda e: 2 if e in host else int(e in reserve))
        for u,v in order:
            if not a[u] & (1<<v):
                continue
            if (a[u].bit_count() <= 3+int(protect and u%2==0) or
                b[v].bit_count() <= 3+int(protect and v%2==1)):
                continue
            a[u] ^= 1<<v
            b[v] ^= 1<<u
            if cut(a,b,live,u,v) is not None:
                a[u] |= 1<<v
                b[v] |= 1<<u
    return mode,a,b

def leaves(a,b,xs,path=()):
    if not xs:
        yield a,b,path
        return
    x = xs[0]
    P = tuple(ids(b[x]))
    assert len(P) == a[x].bit_count() == 3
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

def sweep(n):
    live = (1<<n)-1
    hist,counts,scores = Counter(),Counter(),Counter()
    best,example = None,None
    for i in range(64):
        mode,a,b = parent(n,i)
        assert strong(a,b,live)
        pc,rem = certify(a,b,live)
        assert not rem
        old = {e:s for e,(s,r) in pc.items()}
        xs = tuple(u for u in ids(live) if a[u].bit_count()==b[u].bit_count()==3)
        hist[mode,len(xs)] += 1
        if not 1<=len(xs)<=4:
            continue
        counts[mode,"eligible"] += 1
        left = live ^ sum(1<<x for x in xs)
        has_strong = False
        for aa,bb,path in leaves(a,b,xs):
            counts[mode,"legal"] += 1
            if not strong(aa,bb,left):
                continue
            has_strong = True
            counts[mode,"strong"] += 1
            assert all((aa[u].bit_count(),bb[u].bit_count()) ==
                       (a[u].bit_count(),b[u].bit_count()) for u in ids(left))
            cert,rem = certify(aa,bb,left,old)
            by = tuple(e for e in rem if e not in old)
            inh = tuple(e for e in rem if e in old)
            scores[mode,len(by),len(inh)] += 1
            if best is not None and len(rem)>=best:
                continue
            best = len(rem)
            ch = list(deletion_tests(aa,bb,left))
            assert all(l==f==r for _,l,f,r in ch)
            independent,rr = certify(aa,bb,left)
            assert rr==rem
            example = dict(mode=mode,seed=3000*n+i,parent=a.copy(),splits=path,
                           final=aa.copy(),degrees_in_out=[(u,bb[u].bit_count(),aa[u].bit_count())
                           for u in ids(left)],checks=[sum(s.bit_count()==k for s,*_ in ch)
                           for k in range(3)],removable_bypass=by,removable_inherited=inh,
                           critical_heavy=[e for e in cert if aa[e[0]].bit_count()>3
                                           and bb[e[1]].bit_count()>3])
            if not rem:
                example.update(deletions_S_left_forward_reverse=ch,
                               witnesses_u_v_S_R=[(*e,*w) for e,w in independent.items()])
        counts[mode,"parents_with_strong"] += int(has_strong)
    print("order",n,"double_hist",sorted(hist.items()),flush=True)
    print("counts",sorted(counts.items()),"scores",sorted(scores.items()),flush=True)
    print("minimum",best,"example",example,flush=True)

for n in (16,17):
    sweep(n)
```
