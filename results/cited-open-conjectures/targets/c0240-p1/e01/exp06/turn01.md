```python
import sys
from time import monotonic

sys.setrecursionlimit(20000)

def solve(h):
    n = 9*h
    universe = (1 << n) - 1
    repeat = universe // 511
    low = [((1 << (9-i)) - 1)*repeat for i in range(9)]

    # Bit 9*c+r represents (r,c), for both holes and translation indices.
    def shift(x, i, c):
        y = ((x & low[i]) << i) | ((x & ~low[i]) >> (9-i))
        return ((y << (9*c)) & universe) | (y >> (n-9*c))

    D = repeat*sum(1 << r for r in (0,1,3)) | sum(1 << r for r in (2,5,8))
    placements = [shift(D,i,c) for c in range(h) for i in range(9)]
    target = 1 << (3*h+3)
    assert len(set(placements)) == n and 1 << D.bit_count() == target

    # Every closed set is a translate of one in this local closure.
    local = {D}
    for T in placements:
        local |= {k & T for k in local}

    weights, holemask, orbits, prior = {}, {}, [], []
    for k in sorted(local, key=lambda x: (x.bit_count(), x)):
        if k not in weights:
            w = (1 << k.bit_count()) - sum(v for l,v in prior if l & k == l)
            assert w > 0
            s = sum(1 << j for j,T in enumerate(placements) if k & T == k)
            members = set()
            for c in range(h):
                for i in range(9):
                    kk, ss = shift(k,i,c), shift(s,i,c)
                    weights[kk] = w
                    holemask[ss] = kk
                    members.add(ss)
            orbits.append((s,w,sorted(members)))
        prior.append((k,weights[k]))
    assert sum(w for k,w in prior) == target
    assert len(weights) == len(holemask) == sum(len(m) for s,w,m in orbits)

    # In a clique, translate a member of its earliest orbit to the representative.
    # All other supports must intersect that representative's support.
    orbits.sort(key=lambda t: (t[0].bit_count(), -t[1], t[0]))
    best, witness = target, None
    raw_max = branches = 0
    deadline = monotonic() + 28

    def search(P, chosen, value):
        nonlocal best, witness, branches
        branches += 1
        if branches % 128 == 0 and monotonic() > deadline:
            raise TimeoutError
        if value > best:
            best, witness = value, chosen
        if not P or value + sum(w for s,w in P) <= best:
            return

        # P is weight-descending. Pairwise-disjoint supports form a color
        # class from which a clique can take at most its heaviest vertex.
        bins, bound = [], value
        for s,w in P:
            for j,b in enumerate(bins):
                if not s & b:
                    bins[j] |= s
                    break
            else:
                bins.append(s)
                bound += w
        if bound <= best:
            return

        # Universal vertices can all be included because weights are positive.
        for j,(s,w) in enumerate(P):
            if any(not (s & t) for t,v in P[j+1:]):
                break
        else:
            total = value + sum(w for s,w in P)
            if total > best:
                best, witness = total, chosen + tuple(s for s,w in P)
            return
        chosen += tuple(t for t,v in P[:j])
        value += sum(v for t,v in P[:j])
        tail = P[j+1:]
        search([(t,v) for t,v in tail if t & s], chosen+(s,), value+w)
        search(tail, chosen, value)

    finished = True
    try:
        for j,(s,w,members) in enumerate(orbits):
            if s.bit_count() == 1:
                continue  # This entire neighborhood is the canonical clique.
            P = [(t,v) for _,v,ms in orbits[j:] for t in ms if t != s and t & s]
            raw = w + sum(v for t,v in P)
            raw_max = max(raw_max, raw)
            if raw > best:
                P.sort(key=lambda p: (-p[1], p[0]))
                search(P,(s,),w)
    except TimeoutError:
        finished = False

    print(f"h={h} local={len(local)} classes={len(weights)} orbits={len(orbits)} "
          f"max_raw_noncanonical_bound={raw_max} search_nodes={branches} "
          f"{'optimum' if finished else 'lower_bound'}={best} target={target}", flush=True)

    if witness is not None:
        assert all(s & t for s in witness for t in witness)
        assert sum(weights[holemask[s]] for s in witness) == best
        maxima = []
        for k in sorted((holemask[s] for s in witness), key=int.bit_count, reverse=True):
            if not any(k & m == k for m in maxima):
                maxima.append(k)
        size = sum(w for k,w in weights.items() if any(k & m == k for m in maxima))
        assert size >= best and (not finished or size == best)
        print("COUNTEREXAMPLE: take complements of all submasks of these maximal hole masks:",
              [hex(m) for m in maxima], "exact size", size, "ambient size", 1 << n, flush=True)

for h in (2,4,5,7,8,10,11):
    solve(h)
```
