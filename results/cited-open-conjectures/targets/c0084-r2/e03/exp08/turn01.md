```python
from collections import Counter

e = (1, 2, 3, 4, 5)
x = (2, 1, 3, 5, 4)
U = (7, 6, 3, 9, -10)
h = (-1, 1, 3, 5, 7)
y = (4, 1, 3, 5, 2)

def right(v, s):
    if s == 0:
        return (v[4] - 5, *v[1:4], v[0] + 5)
    a = list(v)
    a[s-1], a[s] = a[s], a[s-1]
    return tuple(a)

def length(v):
    return sum(abs((v[j] - v[i]) // 5) for j in range(5) for i in range(j))

def descent(v):
    if v[4] > v[0] + 5:
        return 0
    return next(s for s in range(1, 5) if v[s-1] > v[s])

def word(v):
    a = []
    while v != e:
        s = descent(v)
        a.append(s)
        v = right(v, s)
    return tuple(reversed(a))

def maximal(v):
    return v[0] > v[1] and v[3] > v[4]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

H = right(right(h, 1), 4)
assert right(x, 0) == h and maximal(x) and maximal(H)
R = word(U)
assert len(R) == length(U) == 19
V = {e}
for s in R:
    V |= {right(v, s) for v in V}
V = sorted(V, key=lambda v: (length(v), v))
idx = {v: i for i, v in enumerate(V)}
L = list(map(length, V))
X, B, C, Y, TOP = map(idx.__getitem__, (x, h, H, y, U))

# For v=p*s reduced, delete either the final s, or one letter of p.
# Strong exchange gives every downward reflection, including noncovers.
down, ideal = [], []
adj = [0] * len(V)
for i, v in enumerate(V):
    D = []
    if v != e:
        s = descent(v)
        p = idx[right(v, s)]
        D = [p] + [idx[right(V[j], s)] for j in down[p]]
    assert len(set(D)) == len(D) == L[i]
    I = 1 << i
    for j in D:
        assert L[j] < L[i]
        adj[i] |= 1 << j
        adj[j] |= 1 << i
        if L[j] == L[i] - 1:
            I |= ideal[j]
    down.append(D)
    ideal.append(I)

assert ideal[TOP].bit_count() == len(V)
assert (adj[X] >> B) & 1 and (adj[X] >> Y) & 1
assert (ideal[C] >> B) & 1 and (ideal[B] >> X) & 1

# Independent full-edge check by affine transpositions on the right.
# Conjugation identifies these endpoints with left-reflection endpoints.
lo = min(min(v) for v in V)
hi = max(max(v) for v in V)
for i, v in enumerate(V):
    A = 0
    for a in range(5):
        for b in range(a + 1, 5):
            for k in range(-((v[b] - lo) // 5), (hi - v[b]) // 5 + 1):
                u = list(v)
                u[a], u[b] = v[b] + 5*k, v[a] - 5*k
                j = idx.get(tuple(u))
                if j is not None:
                    A |= 1 << j
    assert A == adj[i]

above = sum(1 << i for i, I in enumerate(ideal) if (I >> X) & 1)
eligible = adj[X] & above & sum(1 << i for i, v in enumerate(V) if maximal(v))
tops = [i for i, v in enumerate(V) if maximal(v) and (ideal[i] >> C) & 1]

def degree(i, w):
    assert (ideal[w] >> i) & 1
    return (adj[i] & ideal[w]).bit_count()

def details(w, z=None):
    return dict(w=V[w], word=''.join(map(str, word(V[w]))), L=L[w],
                ideal_size=ideal[w].bit_count(), dx=degree(X, w),
                dh=degree(B, w), dH=degree(C, w),
                witness=None if z is None else (V[z], L[z], degree(z, w)),
                eligible_window_length_degree=[
                    (V[j], L[j], degree(j, w)) for j in bits(eligible & ideal[w])])

print("U word, |I_U|, undirected edges:", R, len(V), sum(map(len, down)))
print("x,h,H,y lengths; H window; x--H edge:",
      (L[X], L[B], L[C], L[Y]), H, bool((adj[X] >> C) & 1))
print("U:", details(TOP))
counts, hidden, rescue_shapes, by_length = Counter(), Counter(), Counter(), Counter()
examples = {}
for w in tops:
    m, l = ideal[w], L[w]
    dx, dh = degree(X, w), degree(B, w)
    assert dx >= l and dh == degree(C, w) >= l
    counts["tops"] += 1
    if dx > l:
        counts["positive at x"] += 1
        continue
    counts["zero at x"] += 1
    defective = [j for j in bits(m & above) if degree(j, w) > l]
    if not defective:
        counts["regular throughout [x,w]"] += 1
        continue
    counts["zero at x, positive above"] += 1
    good = [j for j in bits(m & eligible) if degree(j, w) > l]
    covers = sum(L[j] == L[X] + 1 for j in good)
    rescue_shapes[covers, len(good)-covers] += 1
    by_length[l] += 1
    if dh > l:
        counts["zero at x, positive at h"] += 1
        y_status = ("absent" if not ((m >> Y) & 1) else
                    "regular" if degree(Y, w) == l else "defective")
        hidden[y_status, covers, len(good)-covers] += 1
        examples.setdefault(("h positive", y_status, bool(covers)), (w, B))
    if not good:
        counts["counterexamples"] += 1
        examples.setdefault(("COUNTEREXAMPLE",), (w, B if dh > l else defective[0]))
    elif not covers:
        examples.setdefault(("only noncover rescues",), (w, defective[0]))
    else:
        examples.setdefault(("cover rescue",), (w, defective[0]))

print("counts:", dict(counts), "counterexamples:", counts["counterexamples"])
print("zero at x, positive above by top length:", sorted(by_length.items()))
print("rescue histogram (covers,noncovers):", sorted(rescue_shapes.items()))
print("h-positive histogram (y status,defective covers,defective noncovers):",
      sorted(hidden.items()))
for label, (w, z) in examples.items():
    print(label, details(w, z))
```
