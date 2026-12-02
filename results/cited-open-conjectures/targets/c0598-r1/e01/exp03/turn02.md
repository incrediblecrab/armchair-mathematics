```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from operator import or_, and_
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def extend(g, mask):
    n = len(g)
    assert 0 <= mask < 1 << n  # No self-loop or dangling edge.
    return tuple(a | (((mask >> i) & 1) << n) for i, a in enumerate(g)) + (mask,)

def dfs6(g):
    def visit(v, forbidden, remaining):
        return remaining == 1 or any(visit(w, forbidden | g[v], remaining-1)
                                     for w in bits(g[v] & ~forbidden))
    return any(visit(v, 1 << v, 6) for v in range(len(g)))

def subset6(g):
    for verts in combinations(range(len(g)), 6):
        s = sum(1 << v for v in verts)
        deg = [(g[v] & s).bit_count() for v in verts]
        if deg.count(1) != 2 or deg.count(2) != 4:
            continue
        seen = 1 << verts[deg.index(1)]
        for _ in range(5):
            seen |= reduce(or_, (g[v] & s for v in bits(seen)), 0)
        if seen == s:
            return True
    return False

base = extend(tuple((1 << ((i-1)%6)) | (1 << ((i+1)%6)) for i in range(6)), 9)
def legal(g):
    x = dfs6(g)
    assert x == subset6(g)
    return not x

T = [m for m in range(128) if m & 63 and legal(extend(base, m))]
n = 7 + len(T)
moves = list(base) + T.copy()
for v, mask in enumerate(T, 7):
    for h in bits(mask):
        moves[h] |= 1 << v

compat = [127 for _ in T]
hist = Counter()
for i, m in enumerate(T):
    g = extend(base, m)
    for j in range(i, len(T)):
        # In this eight-vertex graph the first extra vertex is 7, not 8.
        ok = tuple(legal(extend(g, T[j] | (edge << 7))) for edge in (0, 1))
        hist[ok] += 1
        if any(ok):
            compat[i] |= 1 << (7+j)
            compat[j] |= 1 << (7+i)
        if ok[1]:
            moves[7+i] |= 1 << (7+j)
            moves[7+j] |= 1 << (7+i)
for v in range(n):
    moves[v] |= 1 << v
assert all((moves[w] >> v) & 1 for v in range(n) for w in bits(moves[v]))

C = list(combinations_with_replacement(range(7), 3))
idx = {c:i for i,c in enumerate(C)}
D = [sorted({idx[tuple(sorted(d))] for d in product(
    *(tuple(bits(base[v] | 1 << v)) for v in c))}) for c in C]
U = (1 << n) - 1
S0 = [U & ~reduce(or_, (moves[v] for v in c)) for c in C]

def fp(universe):
    S = [s & universe for s in S0]
    history = []
    first = None
    while True:
        history.append(sum(s.bit_count() for s in S))
        if first is None and 0 in S:
            first = (len(history)-1, C[S.index(0)])
        pre = [sum(1 << r for r in bits(universe) if moves[r] & s) for s in S]
        N = [s & reduce(and_, (pre[d] for d in ds)) for s,ds in zip(S,D)]
        if N == S:
            return S,history,first
        S = N

S,history,first = fp(U)
print("independently checked types, pair histogram (nonedge legal, edge legal):",
      len(T), sorted(hist.items()))
print("corrected pinned game: round sizes, first empty row, final empty rows:",
      history, first, S.count(0), "of", len(C))
tight = sorted(range(len(C)), key=lambda i:S[i].bit_count())[:6]
for i in tight:
    print("triple", C[i], "pinned survivors", list(bits(S[i] & 127)),
          "outside survivor types", [T[v-7] for v in bits(S[i] & ~127)])

# Each parity triple dominates the core (including the planted vertex), so both
# witness types must occur in any graph with no dominating triple.
even, odd = 21, 42
A = [i for i,t in enumerate(T) if not t & even]
B = [i for i,t in enumerate(T) if not t & odd]
pair_results = Counter()
unresolved = []
for i,j in product(A,B):
    if not compat[i] & (1 << (7+j)):
        pair_results["incompatible"] += 1
        continue
    allowed = compat[i] & compat[j] | (1 << (7+i)) | (1 << (7+j))
    rows,_,empty = fp(allowed)
    if empty is not None:
        pair_results["pinned cops suffice"] += 1
    else:
        pair_results["unresolved"] += 1
        unresolved.append((T[i],T[j]))
print("opposite-parity witness choices, outcomes:", [T[i] for i in A],
      [T[j] for j in B], dict(pair_results))
print("unresolved witness pairs:", unresolved)
```
