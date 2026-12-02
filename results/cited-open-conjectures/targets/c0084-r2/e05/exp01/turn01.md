```python
from collections import Counter

LIMIT = 32
S = "abc"

# (A,B,C,D,h,k) acts by (u,v) -> (Au+Bv+h, Cu+Dv+k).
# The walls of the fundamental alcove 0<u<v<1 are u=0, u=v, v=1.
def right_steps(g):
    A, B, C, D, h, k = g
    return ((-A, B, -C, D, h, k),
            (B, A, D, C, h, k),
            (A, -B, C, -D, h + 2*B, k + 2*D))

identity = (1, 0, 0, 1, 0, 0)
elements, index, words = [identity], {identity: 0}, [""]
for i, g in enumerate(elements):
    if len(words[i]) < LIMIT:
        for s, gs in zip(S, right_steps(g)):
            if gs not in index:
                index[gs] = len(elements)
                elements.append(gs)
                words.append(words[i] + s)

n = len(elements)
length = list(map(len, words))
right = [tuple(index.get(gs, -1) for gs in right_steps(g)) for g in elements]
def value(word):
    i = 0
    for s in word:
        i = right[i][S.index(s)]
        assert i >= 0
    return i

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

bit = [1 << i for i in range(n)]
dr = [sum(1 << j for j, y in enumerate(row) if y >= 0 and length[y] < length[x])
      for x, row in enumerate(right)]
assert 7 not in dr
maxima = [sum(bit[y] for y in range(n) if dr[y] & K == K) for K in range(8)]
def nameK(K):
    return "".join(s for j, s in enumerate(S) if K >> j & 1) or "-"

down, up, lower_covers = [0]*n, [0]*n, [0]*n
ideal, above = bit.copy(), bit.copy()
for y, word in enumerate(words):
    for j in range(len(word)):
        x = value(word[:j] + word[j+1:])  # Evaluate even nonreduced deletions.
        assert length[x] < length[y] and not down[y] & bit[x]
        down[y] |= bit[x]
        up[x] |= bit[y]
        if length[x] + 1 == length[y]:
            lower_covers[y] |= bit[x]
            ideal[y] |= ideal[x]
    if word:
        p, s = value(word[:-1]), S.index(word[-1])
        subwords = ideal[p]
        for x in bits(ideal[p]):
            xs = right[x][s]
            assert xs >= 0
            subwords |= bit[xs]
        assert subwords == ideal[y]

for y in reversed(range(n)):
    for x in bits(lower_covers[y]):
        above[x] |= above[y]

# Independent adjacency check: y*x^{-1} must be an affine line reflection.
# Opposite length parity gives determinant -1. Its orthogonal linear part H
# then squares to I, so the remaining condition is (I+H) offset = 0.
for y, (A, B, C, D, h, k) in enumerate(elements):
    direct = 0
    for x in range(y):
        if (length[y] - length[x]) % 2 == 0:
            continue
        a, b, c, d, p, q = elements[x]
        H, I, J, K = A*a+B*b, A*c+B*d, C*a+D*b, C*c+D*d
        u, v = h-H*p-I*q, k-J*p-K*q
        if (1+H)*u + I*v == 0 and J*u + (1+K)*v == 0:
            direct |= bit[x]
    assert direct == down[y], words[y]

adj = [d | u for d, u in zip(down, up)]
def full_data(w):
    V = ideal[w]
    degree = {x: (adj[x] & V).bit_count() for x in bits(V)}
    assert min(degree.values()) == length[w] == degree[w]
    positive = sum(bit[x] for x, d in degree.items() if d > length[w])
    return degree, positive

def eligible(x, w):
    return up[x] & ideal[w] & maxima[dr[x] & dr[w]]

def entries(mask, degree):
    return [(words[y] or "e", length[y], degree[y]) for y in bits(mask)]

def certificate(x, w, degree, positive):
    witnesses = above[x] & positive
    z = next(bits(witnesses & maxima[dr[x] & dr[w]] or witnesses))
    return dict(x=words[x] or "e", w=words[w] or "e", L=length[w],
                ideal_size=len(degree), K=nameK(dr[x] & dr[w]), dx=degree[x],
                witness=(words[z], length[z], degree[z]),
                eligible=entries(eligible(x, w), degree))

X, Z, R, W = map(value, ("abacb", "abacbab", "bacbabcb", "babcbabcbab"))
assert [length[i] for i in (X, Z, R, W)] == [5, 7, 8, 11]
assert ideal[Z] & bit[X] and ideal[W] & bit[Z] and up[X] & bit[R]
print("Cuts Z<=w<=W: w, L, K, |I_w|, d(X), d(Z), d(R) or None,"
      " number positive above X, eligible positive endpoints (word,length,degree)")
for w in bits(above[Z] & ideal[W]):
    degree, positive = full_data(w)
    print(words[w], length[w], nameK(dr[X] & dr[w]), len(degree),
          degree[X], degree[Z], degree.get(R), (above[X] & positive).bit_count(),
          entries(eligible(X, w) & positive, degree))
    if w == W:
        assert (len(degree), degree[X], degree[Z], degree[R]) == (98, 11, 12, 12)
        print("At original top, complete eligible list:", entries(eligible(X, W), degree))

totals, critical_K, min_jump, fixed, fixed_critical = (Counter() for _ in range(5))
fixed_examples = {}
largest_jump = 0
jump_example = None
for w in range(n):
    degree, positive = full_data(w)
    L = length[w]
    totals["tops"] += 1
    totals["comparable_pairs_including_equality"] += len(degree)
    for x, dx in degree.items():
        if dx > L:
            if x == X:
                fixed["positive_start"] += 1
            continue
        totals["zero_starts"] += 1
        if not above[x] & positive:
            if x == X:
                fixed["zero_regular_above"] += 1
            continue

        totals["critical"] += 1
        K = dr[x] & dr[w]
        critical_K[nameK(K)] += 1
        detectors = eligible(x, w) & positive
        if x == X:
            fixed["zero_critical"] += 1
            old = ("absent" if R not in degree else
                   "ineligible" if not eligible(x, w) & bit[R] else
                   "neutral" if degree[R] == L else "detects")
            seed = ("absent" if Z not in degree else
                    "neutral" if degree[Z] == L else "positive")
            key = (nameK(K), old, seed)
            fixed_critical[key] += 1
            if old != "detects" and key not in fixed_examples:
                fixed_examples[key] = certificate(x, w, degree, positive)
        if not detectors:
            totals["failures"] += 1
            print("COUNTEREXAMPLE:", certificate(x, w, degree, positive))
        else:
            if detectors.bit_count() == 1:
                totals["unique_detector"] += 1
            # BFS numbering is nondecreasing in length.
            gap = length[next(bits(detectors))] - length[x]
            min_jump[gap] += 1
            if gap > largest_jump:
                largest_jump = gap
                jump_example = certificate(x, w, degree, positive)

print("Length ball:", sorted(Counter(length).items()))
print("Global:", dict(totals), "failures =", totals["failures"])
print("Critical by largest admissible K:", sorted(critical_K.items()))
print("Minimum eligible detecting jump:", sorted(min_jump.items()))
print("First example attaining largest minimum jump:", jump_example)
print("Fixed X, all tops containing X:", dict(fixed))
print("Fixed X critical counts by (K, old detector status, old witness status):",
      sorted(fixed_critical.items()))
for key, example in sorted(fixed_examples.items()):
    print("Fixed X replacement example:", key, example)
```
