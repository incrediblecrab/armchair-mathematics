```python
from itertools import permutations, combinations

p = 43
H = (1, 6, 36)
D = {0, 1, 2, 4}
layers = range(7)
unit = sum(1 << (p*j) for j in layers)
full = (1 << (7*p)) - 1
low = [unit * ((1 << t) - 1) for t in range(p)]
high = [full ^ m for m in low]

def translate(B, t):
    return ((B << t) & high[t]) | ((B >> (p-t)) & low[t])

def candidates(i, slope):
    fixed = tuple(int((j-i) % 7 in D) for j in layers)
    zeros = sum(fixed[j] << (p*j) for j in layers)
    triples = [
        tuple(sum(1 << ((sign * pow(3, j+slope*i, p) * h) % p) for h in H)
              for sign in (1, -1))
        for j in layers
    ]
    blocks, groups, seen = [], {}, set()
    for a, b in permutations(layers, 2):
        if fixed[a] != fixed[b]:
            continue
        dest = tuple(a if j == b else j for j in layers)
        R = tuple(3 + fixed[j] + 3*(j == a) - 3*(j == b) for j in layers)
        for bits in range(128):
            B = zeros
            for j in layers:
                B |= triples[j][(bits >> j) & 1] << (p*dest[j])
            assert B.bit_count() == 25 and B not in seen
            seen.add(B)
            if any((B & translate(B, t)).bit_count() != 2 for t in range(1, p)):
                continue
            groups.setdefault(R, []).append(len(blocks))
            blocks.append(tuple(translate(B, t) for t in range(p)))
    assert len(seen) == 2304
    return blocks, groups

def find_clique(domains, adj):
    if not domains:
        return ()
    i = min(domains, key=lambda j: domains[j].bit_count())
    choices = domains[i]
    while choices:
        bit = choices & -choices
        choices ^= bit
        u = bit.bit_length() - 1
        rest = {j: d & adj[i, j][u] for j, d in domains.items() if j != i}
        if all(rest.values()):
            answer = find_clique(rest, adj)
            if answer is not None:
                return ((i, u),) + answer
    return None

for slope in (1, 2):
    rows, groups = zip(*(candidates(i, slope) for i in layers))
    print("h_i =", slope, "* i; self survivors:", [len(r) for r in rows], flush=True)
    adj, quotient, edges = {}, [], []
    for i, j in combinations(layers, 2):
        ij, ji = [0]*len(rows[i]), [0]*len(rows[j])
        qcount = 0
        for R, left in groups[i].items():
            for S, right in groups[j].items():
                if sum(x*y for x, y in zip(R, S)) != 86:
                    continue
                qcount += len(left)*len(right)
                for u in left:
                    B = rows[i][u][0]
                    for v in right:
                        if all((B & C).bit_count() == 2 for C in rows[j][v]):
                            ij[u] |= 1 << v
                            ji[v] |= 1 << u
        adj[i, j], adj[j, i] = ij, ji
        quotient.append(qcount)
        edges.append(sum(mask.bit_count() for mask in ij))
    print("Row pairs in lexicographic order:", list(combinations(layers, 2)))
    print("After layer-count dot product:", quotient)
    print("After all 43 intersections:", edges, flush=True)
    for size in range(7, -1, -1):
        for subset in combinations(layers, size):
            witness = find_clique({i: (1 << len(rows[i]))-1 for i in subset}, adj)
            if witness is not None:
                break
        if witness is not None:
            print("Maximum compatible rows:", size, "; row indices:",
                  sorted(i for i, u in witness), flush=True)
            break
```
