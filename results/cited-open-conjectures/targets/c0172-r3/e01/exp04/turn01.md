```python
from itertools import product, permutations
from collections import Counter
import numpy as np

# A cell has corners A,B,C,D in cyclic order, with A,B on the inner rim.
# Types 0,1 use poles A,C; types 2,3 use poles B,D.
# Even types have path length 2, odd types length 3. Every path edge
# makes a triangle with each pole; insert a degree-three guard in each.
def lock(p, q, s, t, odd):
    return (s not in (p, q) and t not in (p, q)
            and (p == q or (s != t) == bool(odd)))

for L in (2, 3):
    for p, q, s, t in product(range(4), repeat=4):
        def extends(middle):
            path = (s,) + middle + (t,)
            return all(len({pole, x, y}) == 3
                       for x, y in zip(path, path[1:]) for pole in (p, q))
        assert lock(p, q, s, t, L % 2) == any(
            extends(m) for m in product(range(4), repeat=L-1))
print("Endpoint reduction agrees with direct guard-neighborhood tests: 512/512.")

def accepts_cell(k, A, B, C, D, distinct_only):
    p, q, s, t = (A,C,B,D) if k < 2 else (B,D,A,C)
    return (not distinct_only or p != q) and lock(p,q,s,t,k % 2)

def counts(layers, palette, distinct_only, lengths):
    # Inner colors restricted to a fixed palette. All rim vertices
    # already see three colors from an incident triangle and its guard.
    states = [x for x in product(range(4), repeat=layers+1)
              if x[0] < palette and all(a != b for a,b in zip(x,x[1:]))]
    alphabet = list(product(range(4), repeat=layers))
    T = np.array([[[all(accepts_cell(k, x[j], y[j], y[j+1], x[j+1],
                                     distinct_only) for j,k in enumerate(tile))
                    for y in states] for x in states] for tile in alphabet],
                 dtype=np.int64)
    # Quotient only the starting line, with exact orbit multiplicities.
    perms = [p for p in permutations(range(4))
             if set(p[:palette]) == set(range(palette))]
    orbits = Counter(min(tuple(p[i] for i in x) for p in perms) for x in states)
    reps = [states.index(x) for x in orbits]
    weights = np.array(list(orbits.values()), dtype=np.int64)
    I = np.eye(len(states), dtype=np.int64)
    F = [I[reps, :][None, :, :]]
    R = [I[:, reps][None, :, :]]
    for _ in range(max(lengths)//2):
        X = F[-1][:, None] @ T[None, :]
        F.append(X.reshape(-1, len(reps), len(states)))
    for _ in range((max(lengths)+1)//2):
        X = T[:, None] @ R[-1][None, :]
        R.append(X.reshape(-1, len(states), len(reps)))
    out = {}
    for n in lengths:
        a, b = n//2, (n+1)//2
        left = F[a] * weights[None,:,None]
        right = R[b].transpose(0,2,1)
        out[n] = (left.reshape(len(left),-1) @
                  right.reshape(len(right),-1).T).ravel()
    return out

def decode(i, n, layers):
    alphabet = list(product(range(4), repeat=layers))
    word = []
    for _ in range(n):
        i, k = divmod(int(i), len(alphabet))
        word.append(''.join(map(str,alphabet[k])))
    return '/'.join(reversed(word))

for layers, lengths in [(1,range(3,9)), (2,range(3,6))]:
    # The guarded cap has a hub of fixed color 3 and a guard in every
    # hub triangle. A bare hub instead needs >=3 distinct inner colors.
    # Since adjacent inner colors differ, exactly-two palettes are disjoint.
    C2 = counts(layers,2,False,lengths)
    G = counts(layers,3,False,lengths)
    C4 = counts(layers,4,False,lengths)
    D = counts(layers,3,True,lengths)
    for n in lengths:
        bare = C4[n] - 6*C2[n]
        assert np.all(bare >= 0) and np.all(G[n] >= D[n])
        for label, v in [('guarded',G[n]), ('bare',bare),
                         ('guarded/distinct-poles-only',D[n])]:
            zeros = np.flatnonzero(v == 0)
            i = int(np.argmin(v))
            print(f'layers={layers} n={n} {label}: words={len(v)} '
                  f'zero={len(zeros)} min={v[i]} max={v.max()} '
                  f'first-min={decode(i,n,layers)}', flush=True)
```
