```python
from itertools import combinations, combinations_with_replacement, product
from functools import cache
from collections import Counter

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def append(g, m):
    return tuple(a | (((m >> v) & 1) << len(g)) for v, a in enumerate(g)) + (m,)

H = tuple((1 << ((v-1) % 6)) | (1 << ((v+1) % 6)) for v in range(6))
hard = (9, 18, 36, 21, 42)

def p6(g):
    def extend(path, free):
        if len(path) == 6:
            return path
        v = path[-1]
        for w in bits(g[v] & free):
            hit = extend(path + (w,), free & ~(g[v] | (1 << v)))
            if hit:
                return hit
    for v in range(len(g)):
        hit = extend((v,), ((1 << len(g))-1) ^ (1 << v))
        if hit:
            return hit
    return ()

syms = [tuple((a+d*i) % 6 for i in range(6))
        for a in range(6) for d in (-1, 1)]
def image(m, p):
    return sum(1 << p[v] for v in bits(m))

# A single fixed finite graph must supply every reply. Enumerate all induced
# gateway graphs on subsets of the five hard masks, with either a common
# zero neighbor or one private zero leaf per gateway. False twins of cycle
# vertices allow replies of masks 34 and 40 even when the originals are guarded.
def canonical(M, E):
    return min((tuple(sorted(image(m,p) for m in M)),
                tuple(sorted(tuple(sorted((image(a,p),image(b,p)))) for a,b in E)))
               for p in syms)

def make(M, E, zero_mode, clones):
    g = H
    for j,m in enumerate(M):
        g = append(g, m | sum(1 << (6+i) for i in range(j)
                              if tuple(sorted((M[i],m))) in E))
    zs = []
    groups = [range(len(M))] if zero_mode == "shared" else [(i,) for i in range(len(M))]
    for S in groups:
        zs.append(len(g))
        g = append(g, sum(1 << (6+i) for i in S))
    for v in bits(clones):
        g = append(g, g[v])
    return g, sum(1 << z for z in zs)

def game(g, count, off_limit, zero=0, reach=False):
    n = len(g)
    vertices = range(6 if off_limit == 0 else n)
    P = [C for C in combinations_with_replacement(vertices, count)
         if sum(v >= 6 for v in C) <= off_limit]
    ix = {C:i for i,C in enumerate(P)}
    N = [a | (1 << i) for i,a in enumerate(g)]
    full = (1 << n) - 1
    field = sum(1 << i for i in vertices)
    safe, moves = [], []
    for C in P:
        d = 0
        for v in C:
            d |= N[v]
        safe.append(full & ~d)
        D = {tuple(sorted(t)) for t in product(*(tuple(bits(N[v] & field)) for v in C))}
        moves.append(tuple(ix[t] for t in D if t in ix))
    mids = []
    if count == 3:
        for i in range(6):
            C = tuple(sorted(((i-1)%6,i,(i+1)%6)))
            mids.append((ix[C], 1 << ((i+3)%6)))
    W = [s & zero for s in safe] if reach else safe[:]
    ranks = [None] * len(mids)
    def reached(i,b):
        return bool(W[i] & b) == reach
    for t,(i,b) in enumerate(mids):
        if reached(i,b):
            ranks[t] = 0 if reach else 1
    horizon = 0 if reach else 1
    while True:
        memo = {0:0}
        near = []
        for s in W:
            if s not in memo:
                a = 0
                for r in bits(s):
                    a |= N[r]
                memo[s] = a
            near.append(memo[s])
        new = []
        for i,s in enumerate(safe if reach else W):
            for d in moves[i]:
                s &= near[d]
                if not s:
                    break
            new.append((W[i] | s) if reach else s)
        if new == W:
            break
        horizon += 1
        W = new
        for t,(i,b) in enumerate(mids):
            if ranks[t] is None and reached(i,b):
                ranks[t] = horizon
    sizes = [s.bit_count() for s in W]
    return tuple(ranks), (len(P), sum(sizes), min(sizes), max(sizes)), horizon, ix, W, N

seen = set()
counts = Counter()
examples = {}
for k in range(1,6):
    for M in combinations(sorted(hard), k):
        pairs = tuple(combinations(M,2))
        for b in range(1 << len(pairs)):
            E = tuple(pairs[i] for i in bits(b))
            key = canonical(M,E)
            if key in seen:
                continue
            seen.add(key)
            kind = ("mixed" if any(m.bit_count()==2 for m in M) and any(m.bit_count()==3 for m in M)
                    else "opposite" if M[0].bit_count()==2 else "alternating")
            for mode in (("shared","private") if k>1 else ("shared",)):
                label = (kind,mode)
                counts[label,"generated"] += 1
                core,z = make(M,E,mode,0)
                if p6(core):
                    continue
                # P6 has no false twins, so duplicating a vertex preserves P6-freeness.
                g,z = make(M,E,mode,63)
                counts[label,"P6-free"] += 1
                ev,_,_,_,_,_ = game(g,3,0)
                if None not in ev:
                    continue
                counts[label,"forced-position survivor"] += 1
                rr,_,_,_,_,_ = game(g,3,0,z,True)
                if any(t is not None for t in rr):
                    counts[label,"can force zero"] += 1
                score = (not any(t is not None for t in rr),len(g),M,E)
                if label not in examples or score < examples[label][0]:
                    examples[label] = (score,M,E,mode)
print("Family counts: generated / P6-free / at least one losing cycle-confined orientation / can force zero")
for label in sorted({label for label,test in counts}):
    print(label,[counts[label,s] for s in
                 ("generated","P6-free","forced-position survivor","can force zero")],flush=True)

for label,(_,M,E,mode) in sorted(examples.items()):
    # Minimize twins for this core, preferring actual forced entry to a zero
    # rather than abstract survival or merely running around the cycle.
    best = None
    for clones in sorted(range(64),key=lambda b:(b.bit_count(),b)):
        g,z = make(M,E,mode,clones)
        rr,*_ = game(g,3,0,z,True)
        if any(t is not None for t in rr):
            best = (clones,rr)
            break
    if best is None:
        for clones in sorted(range(64),key=lambda b:(b.bit_count(),b)):
            g,z = make(M,E,mode,clones)
            ev,*_ = game(g,3,0)
            if None in ev:
                best = (clones,None)
                break
    clones,rr = best
    g,z = make(M,E,mode,clones)
    assert not p6(g)
    print("Explicit",label,"gateway masks",M,"gateway edges by mask",E,
          "cycle twin bitmask",clones,"order",len(g),"zero reach ranks by middle",rr,flush=True)
    for off in (0,1,3):
        ev,stat,h,ix,W,N = game(g,3,off)
        print(" 3 cops, at most",off,"off original cycle: ranks",ev,
              "placement count / surviving states / min / max",stat,
              "last strict horizon",h,flush=True)
        if off == 0 and ev[2] is None:
            for C in ((0,2,4),(0,1,2),(2,3,4)):
                print("  from robber 5, first move",C,"real surviving replies",
                      tuple(bits(N[5] & W[ix[C]])))
    for c in (1,2):
        _,stat,h,*_ = game(g,c,c)
        print(" unrestricted",c,"cop(s), placement/fixed-point statistics",stat,flush=True)
```
