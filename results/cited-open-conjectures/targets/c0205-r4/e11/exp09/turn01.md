```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

# Local vertices: ac, ad, bc, bd, cd, left gate, right gate.
E = [(0,1),(2,3),(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),
     (5,0),(5,1),(6,2),(6,3)]
A = sorted(E + [(v,u) for u,v in E])
out = [[(j,v) for j,(u,v) in enumerate(A) if u == i] for i in range(7)]
ALL = (1 << len(A)) - 1
V = set(range(7))
O = 7

@lru_cache(None)
def cut_masks(t,h):
    bad, witness = set(), set()
    gates = [(5,O),(O,5),(6,O),(O,6)]
    repairs = [(t,O),(O,h)]
    for ext in range(3):
        # O represents an intact strongly connected exterior core.
        # All three exterior bags intact: they form a bidirectional chain.
        # One deletion in the left/right neighbor: discard that gate's links.
        # One deletion in the opposite bag: intact neighbors are joined by
        # their two opposite repairs; conservatively discard both local repairs.
        # Two external deletions: use no guaranteed exterior paths.
        variants = ([gates+repairs] if ext == 0 else
                    [gates[:2]+repairs,gates[2:]+repairs,gates] if ext == 1
                    else [[]])
        for s in combinations(range(7),2-ext):
            rem = sorted((V | {O}) - set(s))
            for z in range(1,(1<<len(rem))-1):
                X = {v for j,v in enumerate(rem) if z>>j & 1}
                Y = set(rem)-X
                if not any(all(u not in X or v not in Y for u,v in fixed)
                           for fixed in variants):
                    continue
                m = sum(1<<j for j,(u,v) in enumerate(A) if u in X and v in Y)
                if ext == 0:
                    bad.add(m)
                if m:
                    witness.add(m)
    return sorted(bad), sorted(witness)

def patterns(i,mi,mo,m):
    if i == 7:
        if ((mi|mo)&31) == 31 and ((mi&mo)&31).bit_count() == 2:
            yield mi,mo,m
        return
    yield from patterns(i+1,mi,mo,m)
    for j,v in out[i]:
        if mi>>v&1 or (i>=5 and mi>>i&1) or (v>=5 and mo>>v&1):
            continue
        yield from patterns(i+1,mi|1<<v,mo|1<<i,m|1<<j)

hist = Counter()
best = {}
raw = connected = 0
for mi,mo,missing in patterns(0,0,0,0):
    both = [i for i in range(5) if (mi&mo)>>i&1]
    sel = ALL ^ missing
    for t,h in (both,both[::-1]):
        raw += 1
        bad,wit = cut_masks(t,h)
        if any(not (m&sel) for m in bad):
            continue
        connected += 1
        protected = 0
        for m in wit:
            a = m & sel
            if a and not a&(a-1):
                protected |= a
        # Q=1 means (out,in)=(4,3). Each gate misses exactly one
        # incidence globally; it may be missing in the other bag.
        def options(g):
            return [1] if mi>>g&1 else [0] if mo>>g&1 else [0,1]
        for ql,qr in product(options(5),options(6)):
            Q = ((mi & 31) & ~(1<<h)) | ql<<5 | qr<<6
            heavy = sum(1<<j for j,(u,v) in enumerate(A)
                        if (sel>>j)&(Q>>u)&1 and not (Q>>v)&1)
            miss = (heavy & ~protected).bit_count()
            hist[miss] += 1
            L = (ql, ((mi|mo)>>5)&1)
            R = (qr, ((mi|mo)>>6)&1)
            key = (L,R)
            record = (miss,t,h,missing,Q,heavy & ~protected)
            if key not in best or record < best[key]:
                best[key] = record

print("ordered-port local patterns / pass all internal two-deletion connectivity checks:",
      raw,connected)
print("histogram, proved dispensable local heavy arcs per gate-typed pattern:",sorted(hist.items()))
states = list(product(range(2),repeat=2))
def flip(s): return (s[0],1-s[1])
ans = None
for cycle in product(states,repeat=4):
    keys = [(flip(cycle[i-1]),cycle[i]) for i in range(4)]
    if all(k in best for k in keys):
        rec = [best[k] for k in keys]
        item = (sum(r[0] for r in rec),cycle,rec)
        if ans is None or item < ans:
            ans = item
print("minimum cyclic lower bound, right gate signatures and attaining local records:",ans)

if ans:
    adj = [0]*24
    ports = []
    for i,(_,t,h,missing,Q,unprotected) in enumerate(ans[2]):
        lab = [6*i+j for j in range(5)]+[6*((i-1)%4)+5,6*i+5]
        for j,(u,v) in enumerate(A):
            if not (missing>>j)&1:
                adj[lab[u]] |= 1<<lab[v]
        ports.append((lab[t],lab[h]))
    for i,(u,_) in enumerate(ports):
        adj[u] |= 1<<ports[(i+2)%4][1]
    full = (1<<24)-1
    rev = [sum(1<<u for u in range(24) if adj[u]>>v&1) for v in range(24)]
    def reach(rows,root,live):
        seen = todo = 1<<root
        while todo:
            b = todo & -todo
            new = rows[b.bit_length()-1] & live & ~seen
            todo = (todo^b)|new
            seen |= new
        return seen
    def failures():
        ret = []
        for d in range(3):
            for S in combinations(range(24),d):
                live = full ^ sum(1<<s for s in S)
                root = (live & -live).bit_length()-1
                if reach(adj,root,live)!=live or reach(rev,root,live)!=live:
                    ret.append(S)
        return ret
    print("attainer adjacency masks:",adj)
    print("attainer degree histogram:",dict(Counter((a.bit_count(),b.bit_count()) for a,b in zip(adj,rev))))
    fails = failures()
    print("attainer strong deletions:",301-len(fails),"/ 301; first failures:",fails[:5])
    if not fails:
        disp = []
        for u in range(24):
            for v in range(24):
                if adj[u]>>v&1:
                    adj[u] ^= 1<<v
                    rev[v] ^= 1<<u
                    if not failures():
                        disp.append((u,v))
                    adj[u] ^= 1<<v
                    rev[v] ^= 1<<u
        print("attainer dispensable arcs:",disp)
```
