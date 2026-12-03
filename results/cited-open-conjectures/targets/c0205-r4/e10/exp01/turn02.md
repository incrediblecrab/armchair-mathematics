```python
from itertools import combinations, product
import numpy as np

V = set(range(15))
P, Q, z = set(range(7)), set(range(7, 14)), 14
H = {(7,0),(z,0),(z,1),(8,1), (9,2),(9,z),(10,z),(10,3),
     (11,4),(12,4),(12,5),(13,5),(13,6)}
path = [(11,4),(12,4),(12,5),(13,5),(13,6)]
assert 3*7 + 3*7 - 2 + len(H) == 3*7 + 4*8 == 53

def mask(s):
    return sum(1 << v for v in s)

def leaf_test(L, R, F, u, v):
    # ok[t,M]: M contains at least one possible full outgoing star of t.
    # This relaxation enforces only the matching bound at an individual row.
    ok = np.zeros((15, 1 << 15), dtype=bool)
    for t in V:
        fixed = {b for a,b in F if a == t}
        for ns in combinations(sorted(V-{t}), 3 if t in L else 4):
            N = set(ns)
            if (len(N & R) <= 1 if t in L else N-R == fixed):
                ok[t, mask(N)] = True
    for bit in range(15):
        a = ok.reshape(15, -1, 2, 1 << bit)
        a[:,:,1,:] |= a[:,:,0,:]

    counts = []
    for size in range(1, 6):
        examined = survived = 0
        for others in combinations(sorted(V-{u,v}), size-1):
            X = {u, *others}
            xm = mask(X)
            for a,b in combinations(sorted(V-X-{v}), 2):
                U = xm | (1 << a) | (1 << b)
                examined += 1
                # Only u is allowed the additional head v across this cut.
                survived += int(ok[u, U | (1 << v)] and
                                all(ok[t,U] for t in others))
        counts.append((examined, survived))
    assert all(n == 0 for _,n in counts[:4]) and counts[4][1] > 0
    return counts

print("size 1..5, (examined, pass one-sided degree test)")
print("X at 11->4:", leaf_test(P, Q, H, 11, 4))
print("Y at 13->6:", leaf_test(Q, P, {(v,u) for u,v in H}, 6, 13))

# Independently verify the four implications on consecutive X-shore sizes.
# At a common head, disjoint X shores exclude it and its nonheavy predecessors.
# At a common tail the same argument applies to Y shores, of size 13-|X|.
threshold = [5,8,7,6,9]
clauses = [[1],[-5]]
for i, ((u,v),(a,b)) in enumerate(zip(path,path[1:])):
    head = (v == b)
    assert head != (u == a)
    d = sum((h == v if head else t == u) for t,h in H)
    cap = 15 - 1 - (4-d)
    assert cap == 12
    clause = [-(i+1),-(i+2)] if head else [i+1,i+2]
    for x,w in product(range(1,13), repeat=2):
        if (x+w if head else (13-x)+(13-w)) <= cap:
            bits = (x >= threshold[i], w >= threshold[i+1])
            assert any(bit == (lit > 0) for bit,lit in zip(bits,clause))
    clauses.append(clause)

# Replay an empty-clause RUP proof on the resulting five threshold variables.
units = set()
while True:
    active = [[l for l in c if -l not in units]
              for c in clauses if not any(l in units for l in c)]
    if [] in active:
        break
    new = next(c[0] for c in active if len(c) == 1)
    assert new not in units and -new not in units
    units.add(new)
print("checked threshold CNF:", clauses, "unit literals:", sorted(units),
      "empty clause verified")
```
