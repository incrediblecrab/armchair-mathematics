```python
from itertools import combinations, permutations
from collections import defaultdict, Counter

E = [p for p in combinations(range(6),2) if p[0]//2 != p[1]//2]
S = sum(1<<i for i,e in enumerate(E) if 0 in e)
U = 4095 ^ S
v,x,y = 12,13,14
def bits(b):
    while b:
        t = b & -b
        yield t.bit_length()-1
        b ^= t
def base(xy):
    a = [sum(1<<j for j,f in enumerate(E) if set(e).isdisjoint(f)) for e in E]
    a += [0]*3
    for i,j in [(v,x),(v,y)] + ([(x,y)] if xy else []) + [(i,j) for i in bits(S) for j in (x,y)]:
        a[i] |= 1<<j
        a[j] |= 1<<i
    return a
def path_patterns(k):
    ret = defaultdict(set)
    for p in permutations(range(6)):
        if p[0] > p[-1]: continue
        a = [0]*6
        for i,j in zip(p,p[1:]):
            a[i] |= 1<<j
            a[j] |= 1<<i
        ret[tuple(a[i] & ((1<<k)-1) for i in range(k))].add(
            tuple(a[j] & ((1<<k)-1) for j in range(k,6)) +
            (() if k==5 else ((a[4]>>5)&1,)))
    return ret
patterns = {k:path_patterns(k) for k in (4,5)}
def restrictions(a,k):
    for sub in combinations(range(len(a)),k):
        key = tuple(sum(((a[i]>>j)&1)<<pos for pos,j in enumerate(sub)) for i in sub)
        rules = patterns[k].get(key)
        if rules:
            embed = [sum(1<<sub[i] for i in bits(t)) for t in range(1<<k)]
            yield embed[-1], embed, rules
def cat(m):
    return ["N","X","Y","S"][(m>>x)&3]
for xy in (0,1):
    a = base(xy)
    legal = set(m | (z<<x) for m in range(4096) for z in range(4))
    for mask,emb,rules in restrictions(a,5):
        bad = {emb[t] for t, in rules}
        legal = {m for m in legal if m&mask not in bad}
    L = sorted(legal)
    print("xy",xy,"single extra types by (role, number of core neighbors outside star):",
          sorted(Counter((cat(m),(m&U).bit_count()) for m in L).items()),flush=True)
    # Pair compatibility on the entire named graph plus the two extras.
    alltypes = (1<<len(L))-1
    ok = [[alltypes]*len(L) for _ in range(2)]
    for mask,emb,rules in restrictions(a,4):
        groups = defaultdict(list)
        for i,m in enumerate(L):
            groups[m&mask].append(i)
        bm = {k:sum(1<<i for i in ids) for k,ids in groups.items()}
        for p,q,edge in rules:
            targets = bm.get(emb[q],0)
            if targets:
                for i in groups.get(emb[p],()):
                    ok[edge][i] &= ~targets
    I = {c:sum(1<<i for i,m in enumerate(L) if cat(m)==c) for c in "NXYS"}
    print("X->Y compatible ordered type pairs, nonedge, edge, either:",
          [sum((row[i]&I["Y"]).bit_count() for i in bits(I["X"]))
           for row in (ok[0],ok[1],[a|b for a,b in zip(*ok)])],flush=True)

    # Overestimate all connected completions: every possible extra may coexist.
    # In H the only fixed vertices are the core; discard types not attachable to it.
    attach = sum(1<<i for i,m in enumerate(L) if m&4095)
    while True:
        t = attach
        for i in bits(attach):
            t |= ok[1][i]
        if t==attach: break
        attach=t
    # In H-Mx retain the component containing the eight non-star core edges;
    # determine separately all other possible components, not assuming all touch.
    free = attach & (I["N"]|I["Y"])
    main = sum(1<<i for i in bits(free) if L[i]&U)
    while True:
        t = main
        for i in bits(main): t |= ok[1][i]&free
        if t==main: break
        main=t
    print("types connectible to H:",{c:(attach&m).bit_count() for c,m in I.items()},
          "connectible to nonstar core in H-Mx:",
          {c:(main&I[c]).bit_count() for c in "NY"},flush=True)

    # Named-cop relaxation of every complete graph in the template. Disallow
    # initially disconnected extras but include v,x,y as potential robber replies.
    n=15
    M=(1<<(n+len(L)))-1
    named=[(1<<i)|a[i]|sum(1<<(n+j) for j in bits(attach) if L[j]>>i&1)
           for i in range(n)]
    rob=named+[m|((ok[1][i]&attach)<<n)|(1<<(n+i)) for i,m in enumerate(L)]
    active=((1<<n)-1)|(attach<<n)
    from itertools import combinations_with_replacement
    C=list(combinations_with_replacement(range(n),3))
    ix={p:i for i,p in enumerate(C)}
    def moves(p):
        h=[list(bits(named[i]&32767)) for i in p]
        return sorted({ix[tuple(sorted((i,j,k)))] for i in h[0] for j in h[1] for k in h[2]})
    dest=[moves(p) for p in C]
    W=[active&~(named[i]|named[j]|named[k]) for i,j,k in C]
    root=ix[(v,x,x)]
    rows=[]
    # Distinct fixed point masks share the same robber preimage.
    while True:
        r=W[root]
        rows.append((sum(map(int.bit_count,W)),(r&U).bit_count(),
                     ((r>>n)&main).bit_count(),((r>>n)&free&~main).bit_count()))
        pre={}
        for w in set(W):
            if w==0: pre[w]=0; continue
            h=0
            for i in bits(w): h|=rob[i]
            pre[w]=h
        def step(w,ds):
            for d in ds:
                w &= pre[W[d]]
                if not w: break
            return w
        V=[step(w,ds) for w,ds in zip(W,dest)]
        if W==V: break
        W=V
    print("named-only relaxation (total states, root core, root main extras, root other extras):",rows)
    print("root survivor core",list(bits(W[root]&4095)),"extras by role and nonstar degree:",
          sorted(Counter((cat(L[i]),(L[i]&U).bit_count()) for i in bits(W[root]>>n)).items()),flush=True)
```
