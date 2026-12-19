```python
from itertools import permutations, product
from functools import lru_cache

def rr(p, q):
    bids = (p, q)
    pos = [0, 0]
    taken = first = 0
    for t in range(len(p)):
        i = t & 1
        r = bids[i]
        while taken & (1 << r[pos[i]]):
            pos[i] += 1
        b = 1 << r[pos[i]]
        taken |= b
        if not i:
            first |= b
        pos[i] += 1
    return first

def swap(r, j):
    return r[:j] + (r[j+1], r[j]) + r[j+2:]

core_rr = lru_cache(maxsize=16384)(rr)

def test_guards(c):
    full = (1 << c) - 1
    identity = tuple(range(c))
    roots = states = edges = all_checks = boundary_checks = 0
    genuine_blocks = nonbest_replaced = 0
    example = None

    for allow in product(range(1 << (c-1)), repeat=2):
        forbidden_counts = [c-1-a.bit_count() for a in allow]
        K = max(2, 1 + max(forbidden_counts))
        prefixes = [tuple(range(c+i*K, c+(i+1)*K)) for i in range(2)]
        own1 = sum(1 << x for x in prefixes[0])
        maps = []
        for i in range(2):
            layout = list(prefixes[i]) + [prefixes[1-i][0]]
            corepos = []
            jguard = 1
            for j in range(c):
                corepos.append(len(layout))
                layout.append(-1-j)
                if j+1 < c and not (allow[i] & (1 << j)):
                    layout.append(prefixes[1-i][jguard])
                    jguard += 1
            layout.extend(prefixes[1-i][jguard:])
            represented = {corepos[j]: j for j in range(c-1)
                           if allow[i] & (1 << j)}
            maps.append((layout, represented))

        for t2 in permutations(range(c)):
            truth = (identity, t2)
            pre = []
            value = []
            for r in truth:
                b = 0
                masks = []
                for x in r[:-1]:
                    b |= 1 << x
                    masks.append(b)
                pre.append(masks)
                value.append([sum(c-1-j for j,x in enumerate(r) if z & (1 << x))
                              for z in range(full+1)])

            roots += 1
            todo = [truth]
            seen = {truth}
            while todo:
                u = todo.pop()
                states += 1
                old = core_rr(*u)
                bids = tuple(tuple(x if x >= 0 else u[i][-1-x] for x in maps[i][0])
                             for i in range(2))
                assert rr(*bids) == (own1 | old)

                for i in range(2):
                    def replace(pair, bid):
                        return (pair[0], bid) if i else (bid, pair[1])

                    stay = old ^ (full if i else 0)
                    pay = []
                    core_out = []
                    for j in range(c-1):
                        v = replace(u, swap(u[i], j))
                        new = core_rr(*v)
                        core_out.append(new)
                        mine = new ^ (full if i else 0)
                        pay.append(value[i][mine])
                        if not (allow[i] & (1 << j)):
                            if new != old:
                                genuine_blocks += 1
                            continue
                        if any((mine & p).bit_count() > (stay & p).bit_count()
                               for p in pre[i]):
                            edges += 1
                            if v not in seen:
                                seen.add(v)
                                todo.append(v)

                    allowed_best = max([value[i][stay]] +
                                       [v for j,v in enumerate(pay) if allow[i] & (1 << j)])
                    if max(pay) > allowed_best > value[i][stay]:
                        nonbest_replaced += 1
                        if example is None:
                            example = dict(core=c, truth=truth, current=u, allowed_masks=allow,
                                           mover=i+1, Borda_stay=value[i][stay],
                                           Borda_all_core_cuts=pay, full_bids=bids)

                    represented = maps[i][1]
                    for h in range(len(bids[i])-1):
                        newfull = rr(*replace(bids, swap(bids[i], h)))
                        expected = old if h not in represented else core_out[represented[h]]
                        assert newfull == (own1 | expected), (u, allow, i, h, bids)
                        all_checks += 1
                        boundary_checks += (h == K-1)

    print(dict(core=c, truth_mask_pairs=roots, reachable_profile_mask_visits=states,
               retained_masked_edges=edges, full_adjacent_allocation_checks=all_checks,
               last_own_prefix_item_swap_checks=boundary_checks,
               forbidden_core_swaps_that_would_change_allocation=genuine_blocks,
               strictly_profitable_masked_Borda_best_below_unmasked_best=nonbest_replaced,
               first_example=example), flush=True)

for c in (4, 5):
    test_guards(c)
```
