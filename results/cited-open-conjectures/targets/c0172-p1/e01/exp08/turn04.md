```python
from itertools import combinations, product

T = list(combinations(range(4), 3))
B = [(p, 2+i, 2+(i+1)%5) for p in (0, 1) for i in range(5)]
C = range(4)

# Find a small replayable cover of all child-occupancy masks, independently
# of SAT. One template fixes all atom colors and one request per edge slot.
# Bit s of a truth table represents the entire occupancy pattern s.
def certificate(name, faces, deleted, root):
    F = [tuple(v for v in f if v != deleted) for f in faces]
    V = sorted(set().union(*F))
    port = () if root else F[0]
    slots = F if root else F[1:]
    E = [i for i,f in enumerate(slots) if len(f) == 2]
    n = 1 << len(slots)
    U = (1 << n) - 1
    A = [sum(1 << s for s in range(n) if (s >> i) & 1)
         for i in range(len(slots))]
    N = {v: set() for v in V}
    for f in F:
        for x,y in combinations(f, 2):
            N[x].add(y)
            N[y].add(x)

    cover = {}
    for cols in product(C, repeat=len(V)):
        c = dict(zip(V, cols))
        if port and tuple(c[v] for v in port) != tuple(range(len(port))):
            continue
        if root and tuple(dict.fromkeys(cols)) != tuple(range(len(set(cols)))):
            continue
        allowed = U
        covered = dict.fromkeys(V, 0)
        for i,f in enumerate(slots):
            if len({c[v] for v in f}) != len(f):
                allowed &= ~A[i]
            elif len(f) == 3:
                for v in f:
                    covered[v] |= A[i]
        options = [([t for t in C if all(c[v] != t for v in slots[i])]
                    if len({c[v] for v in slots[i]}) == 2 else [-1]) for i in E]
        for requests in product(*options):
            valid = allowed
            for v in V:
                if not valid:
                    break
                base = {c[w] for w in N[v]}
                sees = [U if t in base else 0 for t in C]
                gets_request = U if any(c[w] == 2 for w in N[v]-set(port)) else 0
                incident_edges = 0
                for i,t in zip(E, requests):
                    if v in slots[i] and t != -1:
                        incident_edges |= A[i]
                        sees[t] |= A[i]
                        if t == 2:
                            gets_request |= A[i]
                good = covered[v]
                for a,b,d in combinations(C, 3):
                    good |= sees[a] & sees[b] & sees[d]
                if v in port and len(port) == 2:
                    good |= gets_request
                elif len(N[v]) < 3 and len(base) == len(N[v]):
                    good |= U & ~incident_edges
                valid &= good
            if valid:
                cover.setdefault(valid, (cols, requests))

    missing = U
    chosen = []
    while missing:
        row = max(cover, key=lambda x: (x & missing).bit_count(), default=0)
        if not (row & missing):
            break
        chosen.append(cover[row])
        missing &= ~row

    # Replay only the chosen templates with ordinary neighbor sets, not bitsets.
    def accepts(s, template):
        cols, requests = template
        c = dict(zip(V, cols))
        seen = {v: {c[w] for w in N[v]} for v in V}
        inside = {v: {c[w] for w in N[v]-set(port)} for v in port}
        deg = {v: len(N[v]) for v in V}
        done = set()
        q = dict(zip(E, requests))
        for i,f in enumerate(slots):
            if not (s >> i) & 1:
                continue
            if len({c[v] for v in f}) != len(f):
                return False
            if len(f) == 3:
                done.update(f)
            else:
                assert q[i] in C and all(q[i] != c[v] for v in f)
                for v in f:
                    seen[v].add(q[i])
                    deg[v] += 1
                    if v in port:
                        inside[v].add(q[i])
        return all(v in done or
                   (len(seen[v]) >= 3 or 2 in inside[v]
                    if len(port) == 2 and v in port
                    else len(seen[v]) >= min(3, deg[v])) for v in V)

    uncovered = [s for s in range(n) if not any(accepts(s,t) for t in chosen)]
    assert len(uncovered) == missing.bit_count()
    print(name, "masks", n, "templates", len(chosen), "uncovered", uncovered[:20])
    for cols, req in chosen:
        print(" ", ''.join(map(str, cols)), '/',
              ''.join('.' if t == -1 else str(t) for t in req) or '-')

for label,faces,deleted in [('T',T,None), ('B',B,None),
                            ('T-x',T,0), ('B-pole',B,0), ('B-rim',B,2)]:
    certificate(label + ' port', faces, deleted, False)
    if deleted is not None:
        certificate(label + ' root', faces, deleted, True)
```
