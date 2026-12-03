```python
from collections import Counter
from functools import cache
from itertools import combinations

# Faithful simple-root action: ab has order 3, bc order 4, ac infinite.
A = ((2, -1, -2), (-1, 2, -1), (-4, -2, 2))
E = (1, 0, 0, 0, 1, 0, 0, 0, 1)
abc = "abc"

def right(M, i):
    return tuple(M[3*k+j] - A[i][j]*M[3*k+i]
                 for k in range(3) for j in range(3))

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

# Breadth-first search gives one reduced spelling per element.
mat, word, parent, last = [E], [""], [-1], [-1]
index, R = {E: 0}, []
for v, s in enumerate(word):
    row = []
    if len(s) < 13:
        for i, a in enumerate(abc):
            M = right(mat[v], i)
            if M not in index:
                index[M] = len(word)
                mat.append(M)
                word.append(s+a)
                parent.append(v)
                last.append(i)
            row.append(index[M])
    R.append(row)

N = len(word)
L = list(map(len, word))

def evaluate(s):
    v = 0
    for a in s:
        v = R[v][abc.index(a)]
    return v

def name(v):
    return word[v] or "e"

# I_w by subwords. Independently, all downward reflection neighbors by
# single deletions, including deletions giving a nonreduced spelling.
ideal, down, up = [1], [()], [0]*N
for v in range(1, N):
    h, j = parent[v], last[v]
    I = ideal[h]
    for u in bits(ideal[h]):
        I |= 1 << R[u][j]
    ideal.append(I)
    D = (h,) + tuple(R[u][j] for u in down[h])
    assert len(set(D)) == L[v]
    for u in D:
        assert L[u] < L[v] and (I >> u) & 1
        up[u] |= 1 << v
    down.append(D)

@cache
def above(v):
    b = 1 << v
    return sum(1 << w for w, I in enumerate(ideal) if I & b)

def degree(v, w):
    return L[v] + (up[v] & ideal[w]).bit_count()

def q(v, w):
    return degree(v, w) - L[w]

def positions(s, v):
    for pos in combinations(range(len(s)), L[v]):
        if evaluate("".join(s[i] for i in pos)) == v:
            return pos
    raise AssertionError(("missing subword", s, name(v)))

print("top counts by length 0..13:", [L.count(i) for i in range(14)])
best = None
for g in ("c", "ac", "bc"):
    totals = Counter()
    y_defects, x_defects, detectors, cover_detectors = (Counter() for _ in range(4))
    closest_slice = None
    for y, Y in enumerate(word):
        if L[y] > 4:
            break
        six = tuple(evaluate(g+h+g[::-1]+Y) for h in ("", "a", "b", "ab", "ba", "aba"))
        _, py, ry, pry, rpy, prpy = six
        assert six[0] == y and len(set(six)) == 6
        if any(L[v] <= L[y] for v in six[1:]):
            continue
        totals["coset minima"] += 1
        common = above(pry) & above(rpy)
        totals["common (y,w)"] += common.bit_count()
        for w in bits(common & ~above(prpy)):
            assert all((ideal[w] >> v) & 1 for v in six[:5])
            totals["five-vertex (y,w)"] += 1
            qy = q(y, w)
            assert qy >= 0
            y_defects[qy] += 1
            key = (qy, L[w], L[y], w, y)
            if closest_slice is None or key < closest_slice[0]:
                closest_slice = (key, w, six)
            if qy:
                continue
            assert q(py, w) > 0 and q(ry, w) > 0
            for x in down[y]:
                if L[x]+1 != L[y]:
                    continue
                qx = q(x, w)
                assert qx >= 0
                x_defects[qx] += 1
                if qx:
                    continue
                star = list(bits(up[x] & ideal[w]))
                assert y in star and py not in star
                positive = [u for u in star if q(u, w) > 0]
                k = len(positive)
                kc = sum(L[u] == L[x]+1 for u in positive)
                detectors[k] += 1
                cover_detectors[kc] += 1
                key = (k, kc, L[w], len(star), L[x], g, w, y, x)
                if best is None or key < best[0]:
                    best = (key, g, x, y, py, w, star)

    print("g =", g, dict(totals))
    print("  q(y) on five-vertex pairs:", sorted(y_defects.items()))
    print("  q(x) on lower covers with q(y)=0:", sorted(x_defects.items()))
    print("  positive upward neighbors at zero covers (# : frequency):", sorted(detectors.items()))
    print("  positive upward covers only (# : frequency):", sorted(cover_detectors.items()))
    if closest_slice:
        _, w, six = closest_slice
        print("  minimum-q(y) slice: w =", name(w),
              "; (vertex,ambient degree) in order y,py,ry,pry,rpy,prpy:",
              [(name(v), degree(v, w) if (ideal[w] >> v) & 1 else "outside") for v in six])

if best is None:
    print("No zero lower cover of a zero slice minimum in the specified search.")
else:
    key, g, x, y, z, w, star = best
    print("Minimum detector count:", key[0], "; g,x,y,z=py,w:", g, *map(name, (x,y,z,w)))
    print("Vertices as (word,length,upward count,degree):")
    def record(v):
        return (name(v), L[v], (up[v] & ideal[w]).bit_count(), degree(v,w))
    print("  x,y,z:", list(map(record, (x,y,z))))
    print("  entire upward star of x:", list(map(record, star)))
    zp = positions(word[w], z)
    yp = tuple(zp[i] for i in positions("".join(word[w][i] for i in zp), y))
    xp = tuple(yp[i] for i in positions("".join(word[w][i] for i in yp), x))
    print("  nested 1-based positions in w for x,y,z:",
          [tuple(i+1 for i in p) for p in (xp,yp,zp)])
```
