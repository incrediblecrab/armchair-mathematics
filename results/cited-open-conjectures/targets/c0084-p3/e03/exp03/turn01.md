```python
from collections import Counter
from itertools import combinations

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def scan(name, rank, edges, order, longest):
    A = [[2 * (i == j) for j in range(rank)] for i in range(rank)]
    for i, j, a, b in edges:
        A[i-1][j-1], A[j-1][i-1] = -a, -b

    def reflect(i, root):
        v = list(root)
        v[i] -= sum(a*b for a, b in zip(A[i], root))
        return tuple(v)

    roots = [tuple(int(i == j) for i in range(rank)) for j in range(rank)]
    seen = set(roots)
    for root in roots:
        for i in range(rank):
            r = reflect(i, root)
            if r not in seen:
                seen.add(r)
                roots.append(r)
    assert len(roots) == 2*longest
    ri = {r: k for k, r in enumerate(roots)}
    S = [tuple(ri[reflect(i, r)] for r in roots) for i in range(rank)]

    def mul(p, q):
        return tuple(p[j] for j in q)

    # Breadth-first right multiplication gives reduced words in product order.
    elements = [tuple(range(len(roots)))]
    index = {elements[0]: 0}
    words, parent, last, right = [""], [-1], [-1], []
    for v, p in enumerate(elements):
        row = []
        for i, s in enumerate(S):
            q = mul(p, s)
            if q not in index:
                index[q] = len(elements)
                elements.append(q)
                words.append(words[v] + str(i+1))
                parent.append(v)
                last.append(i)
            row.append(index[q])
        right.append(row)
    L = list(map(len, words))
    assert len(elements) == order and max(L) == longest
    bit = [1 << v for v in range(order)]
    desc = [sum(1 << i for i, y in enumerate(row) if L[y] < L[v])
            for v, row in enumerate(right)]

    # Close all simple reflections under conjugation, including both F4 classes.
    T = right[0].copy()
    known = set(T)
    for t in T:
        for i, s in enumerate(S):
            u = index[mul(s, elements[right[t][i]])]
            if u not in known:
                known.add(u)
                T.append(u)
    T.sort()
    assert len(T) == longest

    I, neighbors, N, up = [], [], [], []
    for v in range(order):
        if v:
            p, i = parent[v], last[v]
            subwords = I[p]
            for u in bits(I[p]):
                subwords |= bit[right[u][i]]
            row = [right[y][i] for y in neighbors[p]]  # t*(p*s_i)
        else:
            subwords, row = 1, T.copy()
        neighbors.append(row)
        assert len(set(row)) == longest
        down = [y for y in row if L[y] < L[v]]
        assert len(down) == L[v]
        from_covers = bit[v]
        for y in down:
            if L[y] == L[v]-1:
                from_covers |= I[y]
        assert subwords == from_covers
        I.append(subwords)
        N.append(sum(bit[y] for y in row))
        up.append(sum(bit[y] for y in row if L[y] > L[v]))
    assert I[-1].bit_count() == order

    if name == "D5":
        # Independent S5 control for nodes 1-2-3-4: sorted prefixes and swaps.
        perms = [tuple(range(1, 6))]
        pid = {perms[0]: 0}
        def swap(p, i, j):
            q = list(p)
            q[i], q[j] = q[j], q[i]
            return tuple(q)
        for p in perms:
            for i in range(4):
                q = swap(p, i, i+1)
                u = right[pid[p]][i]
                if q not in pid:
                    perms.append(q)
                    pid[q] = u
                assert pid[q] == u
        assert len(set(pid.values())) == len(pid) == 120
        sig = {p: tuple(a for k in range(1, 5) for a in sorted(p[:k])) for p in perms}
        swaps = {p: [swap(p, i, j) for i, j in combinations(range(5), 2)]
                 for p in perms}
        for p in perms:
            ideal = {q for q in perms if all(a <= b for a, b in zip(sig[q], sig[p]))}
            iw = I[pid[p]]
            assert iw == sum(bit[pid[q]] for q in ideal)
            for q in ideal:
                assert (N[pid[q]] & iw).bit_count() == sum(y in ideal for y in swaps[q])

    stats = dict.fromkeys((
        "tops", "interval_pairs", "singular_tops", "multi_component_tops",
        "pairs_below_two_or_more_maxima", "zero_pairs_below_any_maximum",
        "zero_pairs_below_two_or_more", "tops_with_zero_intersection",
        "zero_intersection_nonempty_J", "zero_intersection_losing_some_detectors",
        "zero_intersection_losing_all_detectors"), 0)
    detector_hist, jsize_hist = Counter(), Counter()
    best_key = best_record = None
    word = lambda v: words[v] or "e"

    for w, iw in enumerate(I):
        if longest - L[w] < 3:
            continue
        stats["tops"] += 1
        stats["interval_pairs"] += iw.bit_count()
        degree = {v: (N[v] & iw).bit_count() for v in bits(iw)}
        assert degree[w] == L[w] and min(degree.values()) >= L[w]
        positive = sum(bit[v] for v, d in degree.items() if d > L[w])
        if not positive:
            continue
        stats["singular_tops"] += 1
        remaining, covered, overlap, maxima = positive, 0, 0, []
        while remaining:
            m = remaining.bit_length() - 1  # greatest remaining BFS index
            maxima.append(m)
            assert desc[m] & desc[w] == desc[w]
            overlap |= covered & I[m]
            covered |= I[m]
            remaining &= ~I[m]
        starts = overlap & ~positive
        stats["multi_component_tops"] += int(len(maxima) >= 2)
        stats["pairs_below_two_or_more_maxima"] += overlap.bit_count()
        stats["zero_pairs_below_any_maximum"] += (covered & ~positive).bit_count()
        stats["zero_pairs_below_two_or_more"] += starts.bit_count()
        stats["tops_with_zero_intersection"] += bool(starts)
        for x in bits(starts):
            J = desc[x] & desc[w]
            raw = up[x] & positive
            detectors = [y for y in bits(raw) if desc[y] & J == J]
            n = len(detectors)
            detector_hist[n] += 1
            jsize_hist[J.bit_count()] += 1
            stats["zero_intersection_nonempty_J"] += bool(J)
            stats["zero_intersection_losing_some_detectors"] += n < raw.bit_count()
            stats["zero_intersection_losing_all_detectors"] += n == 0
            key = (n, -(raw.bit_count()-n), -J.bit_count(), L[w], w, x)
            if n == 0 or best_key is None or key < best_key:
                record = {
                    "type": name, "w": word(w), "length_w": L[w],
                    "x": word(x), "length_x": L[x], "degree_x": degree[x],
                    "J": [i+1 for i in range(rank) if J & (1 << i)],
                    "maxima_above_x_(word,degree)": [
                        (word(m), degree[m]) for m in maxima if I[m] & bit[x]],
                    "positive_up_before_J": raw.bit_count(),
                    "eligible_up_(left_reflection,endpoint,degree)": [
                        (word(t), word(y), degree[y]) for t, y in zip(T, neighbors[x])
                        if L[y] > L[x] and y in degree and desc[y] & J == J]
                }
                if n == 0:
                    print("COUNTEREXAMPLE", record, flush=True)
                if best_key is None or key < best_key:
                    best_key, best_record = key, record

    print(name, "order", order, "reflections", len(T), "length_range", (0, longest-3))
    print("counts", stats)
    print("eligible_positive_neighbor_histogram", dict(sorted(detector_hist.items())))
    print("common_descent_size_histogram", dict(sorted(jsize_hist.items())))
    print("fewest_detectors_example", best_record, flush=True)

scan("F4", 4, [(1,2,1,1), (2,3,1,2), (3,4,1,1)], 1152, 24)
scan("D5", 5, [(1,2,1,1), (2,3,1,1), (3,4,1,1), (3,5,1,1)], 1920, 20)
```
