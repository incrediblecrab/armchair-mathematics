```python
from itertools import permutations, product, combinations, chain
from math import factorial, prod
import numpy as np

# Direct sweep reachability for every incidence orbit that survived the
# full-arrangement Melchior test. No subarrangement inequality is used here.
profiles = {
    0: ((1,2,4,8,16), (3,5,10,12,22,25)),
    1: ((1,2,4,24), (3,9,14,18,21)),
    3: ((1,2,28), (5,6,9,10,19)),
}
cases = [
    (0,3,(0,4,4,1,2,3),(3,0,2,1,4)),
    (1,1,(2,0,4,1,3),(2,1,3,0,4)),
    (1,3,(4,0,2,1,3),(4,0,1,3,2)),
]

def indices(mask):
    return tuple(i for i in range(10) if mask >> i & 1)

def run(a,b,x,y):
    d,v = profiles[a]
    D,V = profiles[b]
    classes = tuple(map(indices, d + tuple(s<<5 for s in D)))
    events = ([s | (32<<j) for s,j in zip(v,x)]
              + [(s<<5) | (1<<i) for s,i in zip(V,y)])
    for i,j in product(range(5),range(5,10)):
        pair = (1<<i) | (1<<j)
        if not any(f & pair == pair for f in events):
            events.append(pair)
    E = tuple(map(indices, events))
    flip = [[0]*10 for _ in range(10)]
    for k,e in enumerate(E):
        assert min(sum(i<5 for i in e), sum(i>=5 for i in e)) == 1
        for i,j in combinations(e,2):
            assert not flip[i][j]
            flip[i][j] = flip[j][i] = 1<<k
    for i,j in combinations(range(10),2):
        assert bool(flip[i][j]) != any(i in c and j in c for c in classes)

    # Pack all initial orders into bitsets, one bit per order. A parallel
    # class must start contiguous, but its internal order is unrestricted.
    n = factorial(len(classes))*prod(factorial(len(c)) for c in classes)
    starts = np.empty((n,10),dtype=np.uint8)
    row = 0
    for internal in product(*(permutations(c) for c in classes)):
        for order in permutations(internal):
            starts[row] = tuple(chain.from_iterable(order))
            row += 1
    assert row == n
    pos = starts.argsort(axis=1).astype(np.uint8)
    del starts
    all_starts = (1<<n)-1
    lt = {}
    for i,j in combinations(range(10),2):
        lt[i,j] = int.from_bytes(np.packbits(pos[:,i]<pos[:,j],
                                              bitorder="little").tobytes(),"little")
        lt[j,i] = all_starts ^ lt[i,j]
    del pos

    # e is contiguous iff every outside line is on the same side of all
    # members of e. Each comparison differs from its initial value exactly
    # when its pair's unique event has already fired.
    tests = []
    for e in E:
        first = e[0]
        cur = []
        for j in range(10):
            if j in e:
                continue
            for i in e[1:]:
                diff = lt[first,j] ^ lt[i,j]
                toggle = flip[first][j] ^ flip[i][j]
                cur.append((toggle, (all_starts^diff, diff)))
        tests.append(cur)

    # For a fixed start and fired-event set, the current permutation is
    # uniquely determined by the flipped pairs. Merging prefixes at this
    # state preserves existence of completions and deduplicates commutations.
    active = {0: all_starts}
    counts = []
    for depth in range(len(E)+1):
        counts.append((len(active),sum(z.bit_count() for z in active.values())))
        if depth == len(E) or not active:
            break
        nxt = {}
        for fired, initial in active.items():
            for k,requirements in enumerate(tests):
                bit = 1<<k
                if fired & bit:
                    continue
                dest = fired | bit
                old = nxt.get(dest,0)
                usable = initial & ~old
                for toggle,mask in requirements:
                    if not usable:
                        break
                    usable &= mask[(fired & toggle).bit_count() & 1]
                if usable:
                    nxt[dest] = old | usable
        active = nxt
    complete = active.get((1<<len(E))-1,0).bit_count()
    print("profiles", (a,b), "start orders", n, "required events", len(E),
          "max events reached", max(i for i,(m,_) in enumerate(counts) if m),
          "complete start orders", complete, flush=True)
    print("by depth (event sets, reachable start/event-set pairs):", counts, flush=True)
    assert complete == 0

for case in cases:
    run(*case)
```
