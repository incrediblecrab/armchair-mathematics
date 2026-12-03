```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

n = 12
V = (1 << n) - 1
T = (1 << (1 << n)) - 1
one = [sum(1 << m for m in range(1 << n) if m >> v & 1) for v in range(n)]

def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

@lru_cache(None)
def cube(s, positive):
    ans = T
    for v in vertices(s):
        ans &= one[v] if positive >> v & 1 else T ^ one[v]
    return ans

def seed(m):
    a = [0]*n
    edges = [*zip(range(6), range(1,7)), *zip(range(5), range(7,12)),
             *((6,e) for e in range(7,12))]
    edges += [p for i,p in enumerate(combinations(range(7,12),2)) if m >> i & 1]
    for u,v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a

def has_p8(a):
    def grow(v, room, remaining):
        if not remaining:
            return True
        return any(grow(w, room & ~(a[v] | (1 << v)), remaining-1)
                   for w in vertices(a[v] & room))
    return any(grow(v, ((1 << len(a))-1) ^ (1 << v), 7) for v in range(len(a)))

seven = [sum(1 << v for v in vs) for vs in combinations(range(n),7)]
def fresh_obstructions(a):
    # Removing a fresh vertex from an induced P8 leaves one or two paths.
    for s in seven:
        if any((a[v] & s).bit_count() > 2 for v in vertices(s)):
            continue
        rest = s
        cc = []
        while rest and len(cc) < 2:
            start = next((v for v in vertices(rest) if (a[v] & rest).bit_count() < 2), None)
            if start is None:
                break
            chain = []
            v = start
            while True:
                chain.append(v)
                rest ^= 1 << v
                nb = a[v] & rest
                if not nb:
                    break
                assert nb.bit_count() == 1
                v = nb.bit_length()-1
            cc.append(tuple(chain))
        if rest:
            continue
        variants = [tuple(dict.fromkeys((c,c[::-1]))) for c in cc]
        if len(cc) == 1:
            for c in variants[0]:
                yield cube(s,1 << c[0]), (12,)+c
        else:
            for c,d in product(*variants):
                yield cube(s,(1 << c[-1]) | (1 << d[0])), c+(12,)+d

K = tuple(range(5))
states = [(K,6)] + [(tuple(sorted(set(K)-{i}|{5})),7+i) for i in K]
base = seed(0)
moves = []
for C,r in states:
    choices = [tuple(vertices(base[c] | (1 << c))) for c in C]
    dst = {}
    for move in product(*choices):
        d = sum(1 << v for v in set(move))
        if d not in dst or move < dst[d]:
            dst[d] = move
    moves.append(sorted(dst.items(),key=lambda z:(tuple(sorted(z[1])), z[1])))

live = [m for m in range(1024) if not has_p8(seed(m))]
assert len(live) == 244
survivors = []
fails = Counter()
for m in live:
    a = seed(m)
    closed = [x | (1 << v) for v,x in enumerate(a)]
    cuts = list(fresh_obstructions(a))
    ok = T
    for bad,path in cuts:
        ok &= ~bad
    if m in (0,904):
        brute = 0
        for t in range(4096):
            aa = [x | (((t >> v) & 1) << 12) for v,x in enumerate(a)] + [t]
            if not has_p8(aa):
                brute |= 1 << t
        assert ok == brute
    failing = []
    best = None
    cover = {}
    for st, ((C,r), ds) in enumerate(zip(states,moves)):
        blocked = []
        for d,move in ds:
            if d not in cover:
                z = 0
                for v in vertices(d):
                    z |= closed[v]
                cover[d] = z
            if closed[r] & ~cover[d]:
                continue
            possible = 0 if d >> r & 1 else cube(d | (1 << r),1 << r)
            viable = ok & possible
            key = (viable.bit_count(),st,tuple(sorted(move)),move)
            if best is None or key < best[0]:
                best = (key,possible,viable)
            if not viable:
                blocked.append((move,possible))
        if blocked:
            failing.append(st)
    fails[tuple(failing)] += 1
    if not failing:
        survivors.append(m)
    if m in (0,904):
        print("mask",m,"admissible fresh types",ok.bit_count(),"failing state indices",failing)
        if best:
            (count,st,D,move),possible,viable = best
            print("  tightest obligation (C,r), destinations in cop order, viable types:",
                  states[st],move,count,
                  list(vertices(viable)) if count <= 12 else "many")
            if count == 0:
                subset = possible
                proof = []
                while subset:
                    bad,path = max(cuts,key=lambda z:(subset & z[0]).bit_count())
                    new = subset & bad
                    assert new
                    proof.append((path,new.bit_count()))
                    subset ^= new
                print("  P8s covering all",possible.bit_count(),
                      "fresh assignments (12 is fresh; newly covered counts):",proof)
print("cycle-priority screen of six simultaneous obligations: live seeds",len(live),
      "one-step excluded",len(live)-len(survivors),"remaining",len(survivors))
print("histogram by number of failing required states:",
      sorted((j,sum(c for f,c in fails.items() if len(f)==j)) for j in range(7)))
print("remaining masks, bit m for mask m:",hex(sum(1 << m for m in survivors)))
print("remaining masks with fewest exit edges:",sorted(survivors,key=lambda m:(m.bit_count(),m))[:12])
```
