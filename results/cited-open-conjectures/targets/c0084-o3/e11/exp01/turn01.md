```python
from collections import Counter
from functools import cache
from shutil import which

L = 30
abc = "abc"
def step3(v, s):
    a, b, c = v
    if s == 0: return -a, b+2*a, c
    if s == 1: return a+b, -b, c+b
    return a, b+2*c, -c

def step4(v, s):
    a, b, c, d = v
    if s == 0: return -a, b+2*a, c, d
    if s == 1: return a+b, -b, c+b, d+b
    if s == 2: return a, b+2*c, -c, d
    return a, b+2*d, c, -d

# v_i = rho(w alpha_i), with rho(alpha_i)=1. Its sign tests the
# right descent, and this regular dominant functional has trivial stabilizer.
V = [(1,1,1)]
idx = {V[0]: 0}
length = [0]
word = [""]
parent = [None]
for i, v in enumerate(V):
    if length[i] == L: break
    for s in range(3):
        if v[s] < 0: continue
        u = step3(v, s)
        if u not in idx:
            idx[u] = len(V)
            V.append(u)
            length.append(length[i]+1)
            word.append(word[i]+abc[s])
            parent.append((i,s))

N = len(V)
R = [[idx.get(step3(v,s), -1) for s in range(3)] for v in V]
down = [[] for _ in V]
cover = [0]*N
up = [0]*N
ideal = [0]*N
for y in range(N):
    if y:
        p, s = parent[y]
        # All one-letter deletions of one reduced expression, including
        # deletions giving nonreduced words: these give ALL downward edges.
        down[y] = [p] + [R[u][s] for u in down[p]]
        assert len(set(down[y])) == length[y] and min(down[y]) >= 0
    bit = 1 << y
    ideal[y] = bit
    for x in down[y]:
        up[x] |= bit
        if length[x]+1 == length[y]:
            cover[y] |= 1 << x
            ideal[y] |= ideal[x]

def ids(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

pairs = 0
rises = Counter()
near = {}
for w, I in enumerate(ideal):
    vertices = list(ids(I))
    pairs += len(vertices)
    P = 0
    for x in vertices:
        q = length[x] + (up[x] & I).bit_count() - length[w]
        assert q >= 0
        if q: P |= 1 << x
    closure = P
    for y in reversed(vertices):
        if (closure >> y) & 1: closure |= cover[y]
    for x in ids(closure & ~P):
        hits = up[x] & P
        k = length[(hits & -hits).bit_length()-1]-length[x] if hits else None
        rises[k] += 1
        if k != 1: near.setdefault(w, []).append((x,k))

print("C2 tops, pairs, minimum positive-neighbor rises:", N, pairs, dict(rises))
assert (pairs, rises) == (554581, Counter({1:1432, 3:36}))
print("distinct near-miss tops:", len(near), "compiler:", which("g++") or which("clang++"))

@cache
def lifts(w):
    if w == 0: return {(1,1,1,1)}
    out = set()
    for s in range(3):
        if V[w][s] > 0: continue
        p = R[w][s]
        assert length[p]+1 == length[w]
        for v in lifts(p):
            for t in ((2,3) if s == 2 else (s,)):
                assert v[t] > 0
                out.add(step4(v,t))
    return out

total = 0
for w, bases in near.items():  # BFS order: shortest tops first
    pure = set()
    for split in (2,3):
        v = (1,1,1,1)
        for g in word[w]:
            v = step4(v, split if g == "c" else abc.index(g))
        pure.add(v)
    all_w = lifts(w)
    assert pure <= all_w
    mixed = len(all_w)-len(pure)
    total += mixed
    print(length[w], word[w], "mixed", mixed, "bases", ",".join(word[x] or "e" for x,k in bases))
print("total distinct mixed lifts before diagram/inversion symmetry:", total)
```
