```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod
import numpy as np

# Every rank-five basis modulo 9 reduces to a basis B modulo 3.
# A base-only zero sum of length 15 for B scales to length 5Q for
# every lift modulo Q=3^n. Length 14 also suffices at Q=9:
# triple the counts and append the entire three-term short atom.
V = np.array(list(product(range(3), repeat=5)), dtype=np.int16)
pw = 3**np.arange(4, -1, -1)
add = ((V[:,None,:] + V[None,:,:]) % 3) @ pw
mult = np.array([((m*V) % 3) @ pw for m in range(3)])
sx = ((-V) % 3).sum(axis=1)
targets = (15, 14)

def pack(a):
    return np.packbits(a, axis=-1, bitorder="little").view("<u8")

# E[s,z] is a bitset over the last column h. D[s,z] is a bitset
# over the two ordered last columns (g,h). Bits encode feasibility,
# not the number of indexed subsequences.
D = np.empty((7,243,2,243,4), dtype=np.uint64)
for b,target in enumerate(targets):
    E = np.zeros((9,243,4), dtype=np.uint64)
    for s in range(9):
        ok = np.zeros((243,256), dtype=bool)
        for n in range(3):
            ok[:,:243] |= s+n+sx[add[:,mult[n]]] == target
        E[s] = pack(ok)
    for s in range(7):
        D[s,:,b] = (E[s][:,None,:] | E[s+1][add] |
                    E[s+2][add[:,mult[2]]])

@lru_cache(None)
def independent_extensions(W):
    a = np.ones((243,256), dtype=bool)
    w = list(W)
    a[:,243:] = False
    a[w,:] = False
    a[:,w] = False
    rows = np.arange(243)[:,None]
    for m in (1,2):
        a[rows,add[mult[m,None].T,w]] = False
    result = pack(a)
    assert int.from_bytes(result.tobytes(),"little").bit_count() == 216*162
    return result

R = np.array(list(product(range(3), repeat=3)), dtype=np.int16)
p3 = np.array([9,3,1])
maps = [(R[:,p] @ p3).tolist() for p in permutations(range(3))]
s = R.sum(axis=1)
seen, examples = set(), {}
total = no15 = neither = orbits = 0

def save_example(name, mask, A):
    if name not in examples:
        g,h = np.argwhere(np.unpackbits(mask.view(np.uint8),axis=1,
                                        bitorder="little"))[0]
        examples[name] = np.column_stack((A,V[g],V[h])).astype(int)

# First three columns: quotient by all row permutations and all
# permutations of these three columns, retaining exact orbit weights.
for rows in combinations_with_replacement(range(27),5):
    if rows in seen:
        continue
    orbit = {tuple(sorted(m[i] for i in rows)) for m in maps}
    seen.update(orbit)
    A = R[list(rows)]
    z = ((R @ A.T) % 3) @ pw
    W = tuple(sorted(z.tolist()))
    if len(set(W)) != 27:
        continue
    weight = len(orbit)*120//prod(factorial(n) for n in Counter(rows).values())
    allowed = independent_extensions(W)
    hit15,hit14 = np.bitwise_or.reduce(D[s,z],axis=0)
    miss = allowed & ~hit15
    both = miss & ~hit14
    n1 = int.from_bytes(miss.tobytes(),"little").bit_count()
    n2 = int.from_bytes(both.tobytes(),"little").bit_count()
    total += weight*216*162
    no15 += weight*n1
    neither += weight*n2
    orbits += 1
    if n1 > n2:
        save_example("14 but not 15",miss & hit14,A)
    if n2:
        save_example("neither 14 nor 15",both,A)

assert total == prod(243-3**i for i in range(5))
print("ordered independent ternary bases:",total,
      "first-three-column orbits:",orbits,flush=True)
print("length 15:",total-no15,"length 14 but not 15:",no15-neither,
      "neither:",neither,flush=True)

for name,F in examples.items():
    L = V.sum(axis=1) + ((-V @ F.T) % 3).sum(axis=1)
    print(name,"F rows:",F.tolist(),"base-only count-vector histogram:",
          sorted(Counter(L.tolist()).items()),flush=True)
    # Check an actual lift, including every indexed choice, not just
    # feasibility. Use the displayed integer F modulo 9 and h=e_1.
    q = 9
    Y = np.array(list(product(range(q),repeat=5)),dtype=np.int16)
    FY = Y @ F.T
    h = np.array([1,0,0,0,0])
    C = np.array([comb(8,i) for i in range(9)], dtype=np.int64)
    wy = C[Y].prod(axis=1)
    sy = Y.sum(axis=1)
    N = 0
    for a,b,g,j in product(range(2),range(2),range(2),range(3)):
        X = (-FY-a-b*F.sum(axis=1)-(j-2*g)*h) % q
        use = sy + X.sum(axis=1) + a+b+g+j == 45
        weights = wy[use]*C[X[use]].prod(axis=1)
        N += comb(2,j)*sum(map(int,weights))
    print("displayed lift q=9, h=e1: exact indexed N_45 =",N,flush=True)
```
