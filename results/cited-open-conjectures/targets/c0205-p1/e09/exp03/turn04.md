```python
from collections import Counter
from itertools import combinations, permutations

seeds = {
    16: [8264,2564,49176,8321,49188,4232,7425,8232,1601,18434,4418,530,416,1184,40980,2562],
    17: [24644,545,50184,10496,70016,642,1154,98,70160,32928,51201,12296,65810,2072,1093,548,10248],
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

def reach(a, u, live):
    seen = todo = 1<<u
    while todo and seen != live:
        t = todo & -todo
        new = a[t.bit_length()-1] & live & ~seen
        todo = (todo ^ t) | new
        seen |= new
    return seen

def deletion_cases(live):
    return [(s, live ^ s, ((live ^ s) & -(live ^ s)).bit_length()-1)
            for k in range(3) for ss in combinations(ids(live),k)
            for s in [sum(1<<x for x in ss)]]

def passes(a,b,case):
    s,left,u = case
    return reach(a,u,left) == left and reach(b,u,left) == left

def witness(a,b,u,v,live):
    # uv is absent; the caller has already checked that D is strong-3.
    if a[u].bit_count() == 2:
        return a[u]
    if b[v].bit_count() == 2:
        return b[v]
    mandatory = a[u] & b[v]
    if mandatory.bit_count() > 2:
        return None
    def branch(s):
        layers = [1<<u]
        seen = layers[0]
        while not layers[-1] & (1<<v):
            nxt = 0
            for z in ids(layers[-1]):
                nxt |= a[z]
            nxt &= live & ~(seen | s)
            if not nxt:
                return s
            layers.append(nxt)
            seen |= nxt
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

def classify(a,b,live,old=None,stop_on_removable=False):
    old = old or {}
    cert, rem = {}, []
    for u in ids(live):
        for v in ids(a[u]):
            a[u] ^= 1<<v
            b[v] ^= 1<<u
            s = old.get((u,v))
            if s is None or s & ~live:
                s = witness(a,b,u,v,live)
            if s is None:
                rem.append((u,v))
            else:
                assert s.bit_count()==2 and not s & ((1<<u)|(1<<v))
                assert not reach(a,u,live^s) & (1<<v)
                cert[u,v] = s
            a[u] |= 1<<v
            b[v] |= 1<<u
            if rem and stop_on_removable:
                return cert,rem
    return cert,rem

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
        for p,q in pairs:
            aa[p] |= 1<<q
            bb[q] |= 1<<p
        yield from leaves(aa,bb,xs[1:],path+((x,pairs),))

def sweep(n,seed):
    # Exhaust the single two-arc switches of the best labelled parent.
    # This preserves *all* degrees, so every retained parent has the same
    # three split vertices. No post-switch greedy minimization is used.
    full = (1<<n)-1
    rev = transpose(seed)
    xs = tuple(u for u in range(n) if seed[u].bit_count()==rev[u].bit_count()==3)
    assert len(xs)==3
    left = full ^ sum(1<<u for u in xs)
    p_cases, f_cases = deletion_cases(full), deletion_cases(left)
    assert all(passes(seed,rev,c) for c in p_cases)
    assert not classify(seed,rev,full)[1]
    arcs = [(u,v) for u in range(n) for v in ids(seed[u])]
    counts, hist, local_best = Counter(), Counter(), Counter()
    best, example = None,None
    for (u,v),(p,q) in combinations(arcs,2):
        if u==p or v==q or u==q or p==v or seed[u] & (1<<q) or seed[p] & (1<<v):
            continue
        counts["simple_switches"] += 1
        a = seed.copy()
        a[u] ^= (1<<v)|(1<<q)
        a[p] ^= (1<<q)|(1<<v)
        b = transpose(a)
        if not all(passes(a,b,c) for c in p_cases):
            continue
        counts["strong_parents"] += 1
        pc,rem = classify(a,b,full,stop_on_removable=True)
        if rem:
            continue
        counts["minimal_parents"] += 1
        # The inherited subgraph is common to all splits of this parent.
        # Every deletion it passes is automatically passed by every leaf.
        exceptions = [c for c in f_cases if not passes(a,b,c)]
        parent_best = None
        legal = survivors = 0
        for aa,bb,path in leaves(a,b,xs):
            legal += 1
            if not all(passes(aa,bb,c) for c in exceptions):
                continue
            survivors += 1
            cert,rem = classify(aa,bb,left,pc)
            by = tuple(e for e in rem if e not in pc)
            inh = tuple(e for e in rem if e in pc)
            hist[len(by),len(inh)] += 1
            parent_best = len(rem) if parent_best is None else min(parent_best,len(rem))
            if best is not None and len(rem)>=best:
                continue
            best = len(rem)
            assert all(passes(aa,bb,c) for c in f_cases)
            degrees = [(w,bb[w].bit_count(),aa[w].bit_count()) for w in ids(left)]
            assert all((di,do)==(rev[w].bit_count(),seed[w].bit_count())!=(3,3)
                       for w,di,do in degrees)
            # Independent verification: explicitly try every deletion set
            # after deleting each arc, without using inherited certificates.
            brute_rem, cuts = [], []
            for w in ids(left):
                for z in ids(aa[w]):
                    aa[w] ^= 1<<z
                    bb[z] ^= 1<<w
                    failed = next((c for c in f_cases if not passes(aa,bb,c)),None)
                    if failed is None:
                        brute_rem.append((w,z))
                    else:
                        s,L,_ = failed
                        r = reach(aa,w,L)
                        assert not s & ((1<<w)|(1<<z)) and not r & (1<<z)
                        cuts.append((w,z,s,r))
                    aa[w] |= 1<<z
                    bb[z] |= 1<<w
            assert brute_rem == rem
            example = dict(switched_out=((u,v),(p,q)),parent_rows=a.copy(),
                           split_choices=path,final_rows=aa.copy(),degrees_in_out=degrees,
                           deletion_checks_by_size=[sum(s.bit_count()==k for s,_,_ in f_cases)
                                                    for k in range(3)],
                           removable_bypasses=by,removable_inherited=inh)
            if best==0:
                example["all_checks_S_live_forward_reverse"] = [
                    (s,L,reach(aa,w,L),reach(bb,w,L)) for s,L,w in f_cases]
                example["all_witnesses_u_v_S_R"] = cuts
        counts["legal_leaves"] += legal
        counts["strong_leaves"] += survivors
        counts["parents_with_legal"] += bool(legal)
        counts["parents_with_strong"] += bool(survivors)
        if parent_best is not None:
            local_best[parent_best] += 1
    print("order",n,"counts",dict(counts),"parent_minima",sorted(local_best.items()),
          "leaf_scores_(bypass,inherited)",sorted(hist.items()),flush=True)
    print("minimum",best,"first_minimizer",example,flush=True)

for n,seed in seeds.items():
    sweep(n,seed)
```
