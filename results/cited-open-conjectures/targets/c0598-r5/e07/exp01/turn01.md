```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

def append_vertex(G, mask):
    n = len(G)
    return tuple(x | (((mask >> i) & 1) << n) for i, x in enumerate(G)) + (mask,)

def has_p6(G):
    full = (1 << len(G)) - 1
    def grow(last, left, depth):
        nxt = G[last] & left
        if depth == 5:
            return bool(nxt)
        left &= ~G[last]
        while nxt:
            b = nxt & -nxt
            nxt ^= b
            if grow(b.bit_length()-1, left, depth+1):
                return True
        return False
    return any(grow(i, full ^ (1 << i), 1) for i in range(len(G)))

def audit(h):
    full = (1 << h) - 1
    a, b = h, h+1
    base = tuple((1 << ((i-1)%h)) | (1 << ((i+1)%h)) for i in range(h))
    base += (1 << b, 1 << a)
    # A contact's side determines its mandatory opposite-anchor edge.
    def anchored(mask, side, extra):
        return mask | (1 << (a+1-side)) | (extra << (a+side))
    legal = {(m,s,e) for m in range(1,full+1) for s in range(2) for e in range(2)
             if not has_p6(append_vertex(base, anchored(m,s,e)))}
    masks = {m for m,s,e in legal}
    # Every inclusion-minimal cover has distinct private witnesses. Enumerate
    # their choices; other hole vertices can belong to any nonempty subfamily.
    covers = set()
    for k in range(1,h+1):
        for priv in combinations(range(h), k):
            rest = [i for i in range(h) if i not in priv]
            for cols in product(range(1,1<<k), repeat=len(rest)):
                ms = tuple(sorted((1 << p) | sum(1 << x for x,col in zip(rest,cols)
                                                 if (col >> j) & 1)
                                  for j,p in enumerate(priv)))
                if all(m in masks for m in ms):
                    covers.add(ms)
    maps = [[sum(1 << ((shift+sign*i)%h) for i in range(h) if m>>i&1)
             for m in range(1<<h)] for shift in range(h) for sign in (-1,1)]
    reps = sorted({min(tuple(sorted(f[m] for m in ms)) for f in maps) for ms in covers})
    @lru_cache(None)
    def pair_ok(t,u,edge):
        m,s,e = t
        p,v,w = u
        G = append_vertex(base,anchored(m,s,e))
        return not has_p6(append_vertex(G,anchored(p,v,w) | (edge << (h+2))))
    counts, realized, hard, examples = Counter(), Counter(), Counter(), {}
    for ms in reps:
        before = counts[len(ms)]
        def gen(G, types):
            j = len(types)
            if j == len(ms):
                counts[j] += 1
                # Is there a marked hole position with a safe hole reply to
                # EVERY Q-contact move from {a,a,b}? Diagnostic only.
                tough = []
                for i in range(h):
                    R = (G[i] | (1<<i)) & full
                    if all(R & ~G[q] for q in range(h+2,len(G))):
                        tough.append(i)
                if tough:
                    hard[j] += 1
                    examples[j] = (ms, types, G, tough)
                return
            for s in range(2 if j else 1):
                for e in range(2):
                    t = (ms[j],s,e)
                    if t not in legal:
                        continue
                    choices = [tuple(d for d in ((1,) if s!=u[1] else (0,1))
                                     if pair_ok(u,t,d)) for u in types]
                    for ds in product(*choices):
                        N = anchored(ms[j],s,e) | sum(d << (h+2+i) for i,d in enumerate(ds))
                        H = append_vertex(G,N)
                        if j < 2 or not has_p6(H):
                            gen(H, types+(t,))
        gen(base, ())
        realized[len(ms)] += counts[len(ms)] != before
    def hist(xs):
        return dict(sorted(Counter(map(len,xs)).items()))
    print("C",h,"single-contact masks",len(masks),"labeled covers",hist(covers),
          "dihedral covers",hist(reps),"realizable covers",dict(realized),
          "P6-free seeds",dict(counts),"hole has one-round survivor",dict(hard),
          flush=True)
    if examples:
        ms,types,G,tough = examples[max(examples)]
        print("sample: masks, (mask,side,extra), adjacency rows, hole survivors:",
              ms,types,G,tough,flush=True)

for h in (4,5,6):
    audit(h)
```
