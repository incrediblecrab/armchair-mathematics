```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache

cases = [
    ("empty", [42,64,164,146,137,0], [552,6985,14165,8969], 12, [13,9,14,9]),
    ("even", [42,85,242,489,0], [2009,2770,4096,128], 9, [11,12,7,12]),
]
guards = [(1,2),(0,2),(1,3),(0,3)]

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def build(masks):
    g = [0]*(6+len(masks))
    for j,m in enumerate([0,1,2,4,8,17]+masks):
        for i in bits(m):
            assert i < j
            g[i] |= 1 << j
            g[j] |= 1 << i
    return g

def closed(g):
    return [s | (1 << i) for i,s in enumerate(g)]

def connected(g):
    s = 1
    while True:
        t = s
        for i in bits(s):
            t |= g[i]
        if s == t:
            return s == (1 << len(g))-1
        s = t

def p6(g):
    # Count unoriented induced paths, once per six-vertex set inducing P6.
    def walk(first,last,n,free):
        if n == 6:
            return int(first < last)
        return sum(walk(first,j,n+1,free & ~g[last] & ~(1<<j))
                   for j in bits(free & g[last]))
    return sum(walk(i,i,1,((1<<len(g))-1) ^ (1<<i)) for i in range(len(g)))

def safe(B, cops):
    s = (1<<len(B))-1
    for i in cops:
        s &= ~B[i]
    return s

def follow(B,z,w,a,b):
    return [(i,j,B[w] & safe(B,(i,j,z)))
            for i,j in product(bits(B[a]),bits(B[b]))]

def trees(g):
    B = closed(g)
    for z in bits(B[5] & safe(B,(1,2,4))):
        opts = [list(bits(B[z] & safe(B,(a,b,5)))) for a,b in guards]
        if all(opts):
            deep = [[w for w in ws if all(s for i,j,s in follow(B,z,w,a,b))]
                    for (a,b),ws in zip(guards,opts)]
            yield z, all(deep)

def retro(g,k):
    B = closed(g)
    C = list(combinations_with_replacement(range(len(g)),k))
    W = {c:safe(B,c) for c in C}
    counts = [sum(w.bit_count() for w in W.values())]
    states = [W]
    @lru_cache(None)
    def expand(s):
        return 0 if not s else B[(s & -s).bit_length()-1] | expand(s & (s-1))
    while True:
        U = {c:expand(w) for c,w in W.items()}
        T = {}
        for c,s in W.items():
            if s:
                for d in product(*(bits(B[i]) for i in c)):
                    s &= U[tuple(sorted(d))]
                    if not s:
                        break
            T[c] = s
        if T == W:
            break
        states.append(T)
        counts.append(sum(w.bit_count() for w in T.values()))
        W = T
    winning_opening = next((c for c in C if not W[c]),None)
    return states, counts, sum(bool(w) for w in W.values()), len(C), winning_opening

def losing_move(B,states,c,r):
    ckey = tuple(sorted(c))
    for h in range(1,len(states)):
        if not (states[h][ckey] >> r & 1):
            for d in product(*(bits(B[i]) for i in c)):
                dst = tuple(sorted(d))
                if not B[r] & states[h-1][dst]:
                    return h,d,tuple(bits(B[r] & states[0][dst]))
    return None

for name,pins,extra,z,ws in cases:
    m = 6+len(pins)
    # Complete the low-order check omitted in the third-round SAT sweep.
    for n in (m,m+1):
        shallow = deep = 0
        first = None
        for mask in (range(1<<m) if n > m else [None]):
            g = build(pins+([] if mask is None else [mask]))
            if not connected(g):
                continue
            ts = list(trees(g))
            if not ts or p6(g):
                continue
            shallow += 1
            deep += int(any(ok for _,ok in ts))
            if first is None:
                first = (mask,ts)
        print(name,n,"connected labelled graphs passing four-way / follow-up:",
              shallow,deep,"first",first,flush=True)

    g = build(pins+extra)
    B = closed(g)
    assert connected(g) and p6(g) == 0
    assert (B[5] & safe(B,(1,2,4))) >> z & 1
    for (a,b),w in zip(guards,ws):
        assert (B[z] & safe(B,(a,b,5))) >> w & 1
        rows = follow(B,z,w,a,b)
        assert all(s for i,j,s in rows)
        possible = tuple(bits(B[w] & ~B[z]))
        # Smallest set of terminal replies covering every legal guard move.
        cover = next(t for k in range(1,len(possible)+1) for t in combinations(possible,k)
                     if all(any(s >> v & 1 for v in t) for _,_,s in rows))
        print(name,(a,b,5),"w",w,"legal pairs",len(rows),"terminal cover",cover)
    for k in (1,2,3):
        states,counts,survive,total,opening = retro(g,k)
        print(name,k,"cops: states",counts,"surviving openings",survive,"/",total,
              "first cop-winning opening",opening,flush=True)
        if k == 3:
            print(name,"unrestricted refutation from (1,2,4;z):",
                  "(deletion round, ordered cop destinations, all immediately safe replies)",
                  losing_move(B,states,(1,2,4),z),flush=True)
```
