```python
from itertools import combinations, combinations_with_replacement
from collections import Counter

def independent(cols):
    piv = {}
    for x in cols:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if not x:
            return False
        piv[x.bit_length()] = x
    return True

def cyclic_columns(n):
    for p in range(1025, 2048, 2):
        a = [1]
        for _ in range(n):
            x = a[-1] << 1
            a.append(x ^ p if x & 1024 else x)
        if a[n] == 1:
            yield p, a[:n]

def small_transfer(D, n):
    triples = [sum(t) for t in combinations_with_replacement(D, 3)]
    for m in (10, 11):
        if len({x % m for x in D}) != 10:
            continue
        image = {}
        if all(image.setdefault(t % n, t % m) == t % m for t in triples):
            return m
    return None

def hosts(D, n):
    return [sum(1 << ((i+h) % n) for i in D) for h in range(n)]

def good_cosets(H):
    delta = set()
    for h in H:
        x = h
        while x:
            delta.add(x)
            x = (x-1) & h
    delta.add(0)
    buckets = Counter((x & ~31) | ((x & 31).bit_count() & 1) for x in delta)
    return {q for q, size in buckets.items() if size == 16}

def clique65(good):
    labels = sorted(good - {0})
    m = len(labels)
    adj = [sum(1 << j for j, y in enumerate(labels)
               if i != j and (x ^ y) in good) for i, x in enumerate(labels)]
    nodes = 0

    def search(P, k):
        nonlocal nodes
        nodes += 1
        if nodes > 3000:
            raise TimeoutError
        if P.bit_count() < k:
            return None
        order, bound = [], []
        left, col = P, 0
        while left:
            col += 1
            avail = left
            while avail:
                b = avail & -avail
                i = b.bit_length()-1
                left ^= b
                avail = (avail ^ b) & ~adj[i]
                order.append(i)
                bound.append(col)
        for i, c in zip(reversed(order), reversed(bound)):
            if c < k:
                break
            if k == 1:
                return [labels[i]]
            ans = search(P & adj[i], k-1)
            if ans is not None:
                return ans + [labels[i]]
            P ^= 1 << i
        return None

    try:
        witness = search((1 << m)-1, 64)
        return ("excluded" if witness is None else "win",
                None if witness is None else [0] + witness, nodes)
    except TimeoutError:
        return "unfinished", None, nodes

def certify(labels, H, n):
    K = [x for x in range(32) if x.bit_count() % 2 == 0]
    F = {q ^ x for q in labels for x in K}
    assert len(F) == 1040
    for i in range(n):
        b = 1 << i
        F = {x ^ b if x & b and (x ^ b) not in F else x for x in F}
        assert len(F) == 1040
    assert all((x ^ (1 << i)) in F for x in F for i in range(n) if x >> i & 1)
    M = sorted(x for x in F if not any((x | (1 << i)) in F
                                        for i in range(n) if not (x >> i & 1)))
    shifts = [next(j for j, h in enumerate(H) if not ((x | y) & ~h))
              for x, y in combinations_with_replacement(M, 2)]
    print("CERTIFICATE: maximal omission masks", M,
          "host shifts in combinations_with_replacement order", shifts, flush=True)

for n in (29, 31):
    cyclic = list(cyclic_columns(n))
    tally, sizes = Counter(), Counter()
    unresolved, largest = [], []
    example = None
    total_nodes = 0
    for r, s in combinations(range(9, n), 2):
        D = (0, 1, 2, 3, 5, 6, 7, 8, r, s)
        p = next((p for p, a in cyclic if independent(a[i] for i in D)), None)
        if p is not None:
            tally["cyclic_binary"] += 1
            if example is None:
                example = (r, s, p)
            continue
        if small_transfer(D, n) is not None:
            tally["transfer_10_or_11"] += 1
            continue
        H = hosts(D, n)
        good = good_cosets(H)
        sizes[len(good)] += 1
        largest.append((len(good), r, s))
        if 0 not in good:
            tally["K_not_good"] += 1
        elif len(good) < 65:
            tally["fewer_than_65"] += 1
        else:
            status, q, nodes = clique65(good)
            total_nodes += nodes
            tally[status] += 1
            if status == "unfinished":
                unresolved.append((r, s))
            if q is not None:
                print("CANDIDATE", n, r, s, "labels", q, flush=True)
                certify(q, H, n)
                break
    print("n", n, "counts", dict(tally), "binary example (r,s,p)", example,
          "good-label histogram", sorted(sizes.items()),
          "largest (count,r,s)", sorted(largest, reverse=True)[:5],
          "search nodes", total_nodes, "unfinished", unresolved, flush=True)
```
