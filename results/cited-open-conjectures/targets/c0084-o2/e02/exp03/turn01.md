```python
from collections import Counter, defaultdict
from functools import cache

# Affine B3 acting on 8 times the interior alcove point (3,2,1)/8.
# The walls for a,b,c,d are X1=X2, X2=X3, X3=0, X1+X2=1.
S = "abcd"
bound = 14
point = [(3, 2, 1)]
index = {point[0]: 0}
word, parent, letter, step = [""], [-1], [-1], []
layers = [[0]]
for h in range(bound):
    layer = []
    for u in layers[h]:
        x, y, z = point[u]
        row = []
        for s, p in enumerate(((y, x, z), (x, z, y), (x, y, -z),
                               (8-y, 8-x, z))):
            if p not in index:
                index[p] = len(point)
                layer.append(len(point))
                point.append(p)
                word.append(S[s] + word[u])
                parent.append(u)
                letter.append(s)
            row.append(index[p])
        assert len(step) == u
        step.append(row)
    layers.append(layer)

def evaluate(text):
    u = 0
    for ch in reversed(text):
        u = step[u][S.index(ch)]
    return u

def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

N = len(point)
L = list(map(len, word))
B = [1 << i for i in range(N)]
I, downmask, up, upcover = ([0]*N for _ in range(4))
down, cover = [()] * N, [()] * N
I[0] = 1
for u in range(1, N):
    p, s = parent[u], letter[u]
    # All subword products of the chosen reduced expression.
    I[u] = I[p] | sum(B[step[v][s]] for v in members(I[p]))
    # All single deletions, including those giving nonreduced words.
    down[u] = (p,) + tuple(step[v][s] for v in down[p])
    assert len(set(down[u])) == L[u] and all(L[v] < L[u] for v in down[u])
    downmask[u] = sum(B[v] for v in down[u])
    cover[u] = tuple(v for v in down[u] if L[v] == L[u]-1)
    check = B[u]
    for v in cover[u]:
        check |= I[v]
        upcover[v] |= B[u]
    assert check == I[u]
    for v in down[u]:
        up[v] |= B[u]

def degree(w, x):
    return L[x] + (up[x] & I[w]).bit_count()

@cache
def diamonds(z):
    mids = defaultdict(list)
    for y in cover[z]:
        for x in cover[y]:
            mids[x].append(y)
    assert all(len(ys) == 2 for ys in mids.values())
    return [(x, *ys) for x, ys in mids.items()]

def embedding(u, v):
    # One-based positions in word[v] spelling a reduced expression of u.
    found = {0: ()}
    for j in range(L[v], 0, -1):
        s = S.index(word[v][j-1])
        for t, pos in list(found.items()):
            if len(pos) < L[u]:
                r = step[t][s]
                if L[r] == L[t]+1 and r not in found:
                    found[r] = (j,) + pos
    return found[u]

b = evaluate("b")
seeds = []
for outer in "ad":
    seed = evaluate(("c"+outer+"b")*2 + "c"+outer)
    assert seed == evaluate("b" + ("bc"+outer)*3)
    assert (L[seed], degree(seed, 0), degree(seed, b)) == (8, 8, 9)
    seeds.append(seed)
    print("seed, length, interval size, d(e), d(b):",
          word[seed], L[seed], I[seed].bit_count(), degree(seed, 0), degree(seed, b))
required = B[seeds[0]] | B[seeds[1]]
mixed = sum(B[u] for u in range(N) if "a" in word[u] and "d" in word[u])
prefix = {evaluate(("cadb"*4)[:h]): ("cadb"*4)[:h] for h in range(11, 15)}
assert all(L[w] == len(text) and I[w] & required == required for w, text in prefix.items())

cols = ("tops", "vertices", "positive", "mixed_positive", "zero_below_positive",
        "zero_below_positive_only_jump_detects", "lookup_failures",
        "mixed_positive_diamonds", "zero_bottom", "zero_bottom_and_middles",
        "also_all_other_covers_zero", "also_all_jumps_zero")
stats = [Counter() for _ in layers]
best = failure = None
for w in range(N):
    if I[w] & required != required:
        continue
    h, st = L[w], stats[L[w]]
    P = closure = marked = 0
    for v in members(I[w]):
        d = degree(w, v)
        assert d >= h
        if d > h:
            P |= B[v]
            closure |= I[v]
            marked |= downmask[v]
    zero_below = closure & ~P
    bad = zero_below & ~marked
    st["tops"] += 1
    st["vertices"] += I[w].bit_count()
    st["positive"] += P.bit_count()
    st["mixed_positive"] += (P & mixed).bit_count()
    st["zero_below_positive"] += zero_below.bit_count()
    st["zero_below_positive_only_jump_detects"] += sum(
        not (upcover[x] & P) for x in members(zero_below & marked))
    st["lookup_failures"] += bad.bit_count()
    if bad and failure is None:
        x = next(members(bad))
        z = next(v for v in members(P) if I[v] & B[x])
        failure = (w, x, z)
    for z in members(P & mixed):
        for x, y1, y2 in diamonds(z):
            st["mixed_positive_diamonds"] += 1
            if P & B[x]:
                continue
            st["zero_bottom"] += 1
            nm = int(bool(P & B[y1])) + int(bool(P & B[y2]))
            ncover = (P & upcover[x]).bit_count()
            nedge = (P & up[x]).bit_count()
            if nm == 0:
                st["zero_bottom_and_middles"] += 1
                if ncover == 0:
                    st["also_all_other_covers_zero"] += 1
                    if nedge == 0:
                        st["also_all_jumps_zero"] += 1
            key = (nm, ncover, nedge, h, w, x, z)
            if best is None or key < best[0]:
                best = (key, w, x, z, y1, y2)
    if w in prefix:
        print("prefix, |I|, d(e), d(b), #P, #mixed P, #zero below P, #fail:",
              prefix[w], I[w].bit_count(), degree(w, 0), degree(w, b),
              P.bit_count(), (P & mixed).bit_count(), zero_below.bit_count(), bad.bit_count())

print("length ball shells:", [len(layer) for layer in layers])
print("length", *cols)
for h, st in enumerate(stats):
    if st["tops"]:
        print(h, *(st[k] for k in cols))
print("total", *(sum(st[k] for st in stats) for k in cols))

def show(label, w, x, z, *mids):
    name = lambda u: word[u] or "e"
    print(label, "w,x,z:", name(w), name(x), name(z),
          "lengths:", (L[w], L[x], L[z]), "d(x),d(z):", (degree(w,x), degree(w,z)))
    print("x in z; z in w (one-based reduced subword positions):",
          embedding(x,z), embedding(z,w))
    if mids:
        print("diamond middles (word,degree):", [(name(y), degree(w,y)) for y in mids])
    print("ALL upward reflection neighbors of x (word,length jump,degree):",
          [(name(y), L[y]-L[x], degree(w,y)) for y in members(up[x] & I[w])])

if best is not None:
    show("Closest mixed-support diamond", *best[1:])
if failure is not None:
    show("LOOKUP COUNTEREXAMPLE", *failure)
```
