```python
def add_edge(adj, u, v):
    adj[u] |= 1 << v
    adj[v] |= 1 << u

def induced_path(adj, k, allowed):
    def extend(path, available):
        if len(path) == k:
            return path
        neighbors = adj[path[-1]]
        choices = available & neighbors
        # Later vertices cannot touch the endpoint we are leaving.
        later = available & ~neighbors
        while choices:
            bit = choices & -choices
            choices ^= bit
            found = extend(path + (bit.bit_length() - 1,), later)
            if found is not None:
                return found
        return None

    for u in range(len(adj)):
        if allowed & (1 << u):
            found = extend((u,), allowed ^ (1 << u))
            if found is not None:
                return found
    return None

def verify(adj, path, k):
    return len(path) == len(set(path)) == k and all(
        bool(adj[u] & (1 << path[j])) == (j == i + 1)
        for i, u in enumerate(path) for j in range(i + 1, k)
    )

total = free = 0
for q, D, steps in [
    (3, (0, 1, 3, 9), (1,)),
    (4, (0, 1, 4, 14, 16), (1,)),
    (4, (0, 1, 4, 14, 16), (1, 4)),
]:
    v, k = q*q + q + 1, q + 3
    base = [0] * (2*v)  # line i = i; point j = v+j
    for i in range(v):
        for d in D:
            add_edge(base, i, v + (i+d) % v)
        for d in steps:
            add_edge(base, i, (i+d) % v)

    # Look for a single certificate avoiding all switch endpoints.
    witness = induced_path(base, k, ((1 << v) - 1) & ~0x7f)
    for switched in (False, True):
        template = base.copy()
        if switched:
            for a, b in ((0, 1), (5, 6)):
                assert template[a] & (1 << b)
                template[a] &= ~(1 << b)
                template[b] &= ~(1 << a)
            for a, b in ((0, 5), (1, 6)):
                assert not template[a] & (1 << b)
                add_edge(template, a, b)

        masks = 1 << (v // 2)
        survivors = []
        for mask in range(masks):
            adj = template.copy()
            for d in range(1, v // 2 + 1):
                if mask & (1 << (d-1)):
                    for i in range(v):
                        add_edge(adj, v+i, v + (i+d) % v)

            path = induced_path(adj, k, (1 << (2*v)) - 1)
            if path is None:
                survivors.append(mask)
            else:
                assert verify(adj, path, k)
            if witness is not None:
                assert verify(adj, witness, k) and path is not None

        total += masks
        free += len(survivors)
        print(f"q={q} steps={steps} switched={switched} "
              f"path_free={len(survivors)}/{masks} "
              f"survivor_masks={survivors} common_line_path={witness}")
print(f"Total constructions: {total}; graphs requiring a cop fixed point: {free}")
```
