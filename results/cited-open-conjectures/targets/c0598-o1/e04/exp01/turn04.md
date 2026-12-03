```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bm(vs):
    return sum(1 << v for v in vs)

T = [0x9,0xa,0xb,0xd,0x11,0x12,0x13,0x14,0x15,0x22,0x24,0x25,0x26,0x28,0x2a,0x32]
upper = [
    "11 12 13 14 15 22 24 25 26 28 2a 32",
    "b d 12 14 15 24 25 26 2a",
    "d 12 13 14 15 22 24 25 26 2a 32",
    "12 13 14 15 22 24 25 26 2a 32",
    "15 22 24 25 26 28 2a 32",
    "14 15 24 25 26 28 2a",
    "15 24 25 26 28 2a 32",
    "24 28 2a",
    "22 24 25 26 28 2a 32",
    "2a",
    "28 2a 32",
    "26 2a 32",
    "2a 32",
    "32",
    "32",
    ""
]
n = 6 + len(T)
A = [0]*n
def join(i,j):
    assert i != j
    A[i] |= 1<<j
    A[j] |= 1<<i
for v in range(6):
    join(v,(v+1)%6)
for i,t in enumerate(T,6):
    for j in bits(t):
        join(i,j)
    for tj in upper[i-6].split():
        j = 6+T.index(int(tj,16))
        assert i < j
        join(i,j)

@lru_cache(maxsize=131072)
def near(x):
    if not x:
        return 0
    b = x & -x
    return b | A[b.bit_length()-1] | near(x ^ b)

def arena(allowed, k):
    C = list(combinations_with_replacement(bits(allowed),k))
    ix = {c:i for i,c in enumerate(C)}
    M = [tuple({ix[tuple(sorted(d))] for d in product(*[
                tuple(bits(near(1<<v) & allowed)) for v in c])}) for c in C]
    dom = [near(bm(set(c))) for c in C]
    return C,M,dom

def solve(active, arena_data, shortcut=False):
    C,M,dom = arena_data
    S = [active & ~x for x in dom]
    layers = []
    while True:
        if shortcut and not all(S):
            return False
        layers.append(S)
        R = [near(x) for x in S]
        N = []
        for x,moves in zip(S,M):
            if x:
                for j in moves:
                    x &= R[j]
                    if not x:
                        break
            N.append(x)
            if shortcut and not x:
                return False
        if S == N:
            return True if shortcut else layers
        S = N

rim3 = arena(63,3)
full = (1<<n)-1
original = solve(full,rim3)
assert [sum(x.bit_count() for x in l) for l in original] == [300,180,148,140]

# Evasion with fixed rim cops is monotone under adding exterior vertices.
# Thus prune the descendants of every failed deletion.
valid = Counter()
best = None
def visit(active, start=6):
    global best
    if not solve(active,rim3,True):
        return
    size = active.bit_count()
    valid[size] += 1
    key = (size, sum((A[v]&active).bit_count() for v in bits(active))//2, active)
    if best is None or key < best:
        best = key
    for v in range(start,n):
        visit(active ^ (1<<v),v+1)
visit(full)
active = best[-1]
V = list(bits(active))
def lab(v):
    return f"r{v}" if v<6 else f"x{T[v-6]:02x}"
def labs(vs):
    return tuple(map(lab,vs))
print("rim-evading induced subgraphs retaining the rim, by order:",sorted(valid.items()))
print("chosen order, edges:",best[:2],"vertices:",labs(V))
exterior = [v for v in V if v>=6]
print("exterior edges:",[labs((i,j)) for i,j in combinations(exterior,2) if A[i] & (1<<j)])
print("exterior nonedges:",[labs((i,j)) for i,j in combinations(exterior,2) if not A[i] & (1<<j)])

pathcounts = Counter()
def extend(v,free,h):
    pathcounts[h] += 1
    if h < 6:
        for w in bits(A[v]&free):
            extend(w,free & ~A[v],h+1)
for v in V:
    extend(v,active ^ (1<<v),1)
print("oriented induced paths, orders 1..6:",[pathcounts[h] for h in range(1,7)])
assert pathcounts[6] == 0

def summary(name,data):
    C,M,dom = data
    layers = solve(active,data)
    print(name,"cop multisets",len(C),"safe-state layers",
          [sum(x.bit_count() for x in l) for l in layers],
          "fixed-point multiplicities",sorted(Counter(x.bit_count() for x in layers[-1]).items()))
    if all(layers[-1]):
        return False
    h,i = min((d,i) for d,l in enumerate(layers,1) for i,x in enumerate(l) if not x)
    print("best start",labs(C[i]),"worst capture turn",h)
    if h>1:
        for r in bits(layers[0][i]):
            rank = next(d for d,l in enumerate(layers,1) if not l[i] & (1<<r))
            j = next(j for j in M[i] if not near(1<<r) & layers[rank-2][j])
            print("  against",lab(r),"rank",rank,"move to",labs(C[j]))
    return True

assert not summary("designated rim, three cops",rim3)
wins = []
for k in (1,2,3):
    wins.append(summary(f"unrestricted, {k} cops",arena(active,k)))
print("exact unrestricted cop number:",wins.index(True)+1 if any(wins) else ">3")
```
