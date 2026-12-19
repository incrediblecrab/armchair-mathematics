```python
from bisect import bisect_left
from collections import Counter
from time import monotonic

start = monotonic()
H = 41
origin = (3, 2, 1)

# Interior alcove point in coordinates scaled by 8. Multiplication is on the left.
def moves(p):
    i, j, k = p
    return ((j, i, k), (i, k, j), (i, j, -k), (8-j, 8-i, k))

def geometric_length(p):
    # Count separating hyperplanes for the nine positive finite roots.
    return (sum(abs(i // 8) for i in p)
            + sum(abs((p[i] + s*p[j]) // 8)
                  for i in range(3) for j in range(i+1, 3) for s in (-1, 1)))

pts = [origin]
idx = {origin: 0}
length = [0]
parent = [-1]
letter = [-1]
step = []
for v, p in enumerate(pts):
    if length[v] == H:
        break
    row = []
    for s, q in enumerate(moves(p)):
        u = idx.get(q)
        if u is None:
            u = len(pts)
            idx[q] = u
            pts.append(q)
            length.append(length[v] + 1)
            parent.append(v)
            letter.append(s)
        row.append(u)
    step.append(row)

N = len(pts)
cut = [bisect_left(length, h) for h in range(H+2)]
assert all(length[v] == geometric_length(p) for v, p in enumerate(pts))
# Independent shell-size check: affine B3 growth series, exponents 1,3,5.
growth = [1] + [0]*H
for m in (1, 3, 5):
    growth = [sum(growth[max(0, i-m):i+1]) for i in range(H+1)]
    for i in range(m, H+1):
        growth[i] += growth[i-m]
assert growth == [cut[h+1]-cut[h] for h in range(H+1)]

down = [()]
up = [[] for _ in pts]
covers = [[] for _ in pts]
for y in range(1, N):
    p, s = parent[y], letter[y]
    # Delete the initial letter, or multiply EVERY deletion of the tail by s.
    ds = (p,) + tuple(step[v][s] for v in down[p])
    assert len(set(ds)) == length[y]
    down.append(ds)
    for x in ds:
        assert length[x] < length[y]
        up[x].append(y)
        if length[x] + 1 == length[y]:
            covers[x].append(y)
del down, step
print("ball, downward edges:", N, sum(map(len, up)), flush=True)

def word(v):
    a = []
    while v:
        a.append("abcd"[letter[v]])
        v = parent[v]
    return "".join(a)

def subwords(v):
    S = {origin}
    for c in reversed(word(v)):
        s = "abcd".index(c)
        S |= {moves(p)[s] for p in S}
    return S

def independent_star(w, x, y=None, z=None):
    I = subwords(w)
    assert pts[x] in I
    M = max(abs(a) for p in I for a in p)
    K = 2*M//8 + 1

    def star(p):
        # All short mirrors p_i=8k and long mirrors p_i +/- p_j=8k.
        # If both endpoints lie in I, then |8k| <= 2M.
        out = set()
        for k in range(-K, K+1):
            for i in range(3):
                q = list(p)
                q[i] = 16*k-p[i]
                if tuple(q) in I:
                    out.add(tuple(q))
                for j in range(i+1, 3):
                    for s in (-1, 1):
                        q = list(p)
                        h = p[i] + s*p[j] - 8*k
                        q[i] -= h
                        q[j] -= s*h
                        if tuple(q) in I:
                            out.add(tuple(q))
        assert p not in out
        return out

    p = pts[x]
    neighbors = star(p)
    L = geometric_length(pts[w])
    assert len(neighbors) == L
    ups = sorted((idx[q] for q in neighbors if geometric_length(q) > geometric_length(p)),
                 key=lambda u: (length[u], word(u)))
    degrees = [(word(u), len(star(pts[u]))) for u in ups]
    print("independent star:", dict(w=word(w), x=word(x), top_length=L,
          interval_size=len(I), degree_x=len(neighbors), upward_degrees=degrees), flush=True)
    if z is not None:
        assert pts[z] in I and p in subwords(z)
        assert pts[y] in subwords(z) and p in subwords(y)
        assert geometric_length(pts[y]) == geometric_length(p)+1
        assert pts[y] in neighbors and pts[z] in star(pts[y])
        dz = len(star(pts[z]))
        assert dz > L and all(d == L for _, d in degrees)
        print("certified hit:", dict(y=word(y), z=word(z), degree_z=dz), flush=True)
    return sum(d > L for _, d in degrees)

def planes(rows):
    # Binary planes of column sums, using carry-save triples of Python bitsets.
    out = []
    while rows:
        carry = []
        while len(rows) >= 3:
            a = rows.pop()
            b = rows.pop()
            c = rows[-1]
            h = a ^ b
            rows[-1] = h ^ c
            carry.append((a & b) | (h & c))
        if len(rows) == 2:
            a, b = rows
            out.append(a ^ b)
            carry.append(a & b)
        else:
            out.append(rows[0])
        rows = carry
    return out

total_hist = Counter()
total_pairs = total_relevant_tops = 0
best = None
print("columns: length, tops, interval pairs, tops with zero below positive, "
      "zero-source pairs below positives, detector histogram", flush=True)

for L in range(H+1):
    lo, hi = cut[L:L+2]
    nt = hi-lo
    # Bit j always means top lo+j. No top or source is removed by a seed filter.
    inside = [0]*lo + [1 << j for j in range(nt)]
    positive = [0]*hi
    reaches = [0]*hi
    V = [0]*hi
    pairs = nt
    relevant_tops = 0
    hist = Counter()
    for x in range(lo-1, -1, -1):
        member = above = coverV = 0
        for y in covers[x]:
            member |= inside[y]
            above |= reaches[y]
            coverV |= V[y]
        inside[x] = member
        pairs += member.bit_count()

        adj = up[x][:bisect_left(up[x], hi)]
        count = planes([inside[y] for y in adj])
        k = L-length[x]
        # q=0 iff updegree=k. Check nonnegativity as well.
        eq = member
        for j in reversed(range(max(len(count), k.bit_length()))):
            b = count[j] if j < len(count) else 0
            if (k >> j) & 1:
                assert not (eq & ~b), ("negative defect", L, word(x))
                eq &= b
            else:
                eq &= ~b
        positive[x] = member ^ eq
        reaches[x] = above | positive[x]

        direct = 0
        detector_rows = []
        if eq:
            for y in adj:
                a = positive[y] & eq
                if a:
                    direct |= a
                    detector_rows.append(a)
        V[x] = direct
        U = eq ^ direct
        hit = U & coverV
        if hit:
            bit = hit & -hit
            w = lo + bit.bit_length()-1
            y = next(y for y in covers[x] if V[y] & bit)
            z = next(z for z in up[y] if z < hi and positive[z] & bit)
            independent_star(w, x, y, z)
            raise SystemExit
        # Reachability was computed from covers, independently of detector counts.
        assert direct == (eq & above), ("reachability mismatch", L, word(x))
        if not direct:
            continue
        relevant_tops |= direct
        parts = [(0, direct)]
        for j, b in enumerate(planes(detector_rows)):
            split = []
            for n, mask in parts:
                one = mask & b
                if mask ^ one:
                    split.append((n, mask ^ one))
                if one:
                    split.append((n + (1 << j), one))
            parts = split
        for n, mask in parts:
            assert n > 0
            hist[n] += mask.bit_count()
            if best is None or n < best[0]:
                best = (n, lo + (mask & -mask).bit_length()-1, x)

    total_pairs += pairs
    total_relevant_tops += relevant_tops.bit_count()
    total_hist.update(hist)
    print(L, nt, pairs, relevant_tops.bit_count(), sum(hist.values()),
          dict(sorted(hist.items())), flush=True)

print("COMPLETE:", dict(tops=N, pairs=total_pairs, U_to_V_covers=0,
      tops_with_zero_below_positive=total_relevant_tops,
      zeros_below_positives=sum(total_hist.values()),
      detector_histogram=dict(sorted(total_hist.items())),
      minimum=min(total_hist, default=None), seconds=round(monotonic()-start, 2)), flush=True)
if best is not None:
    n, w, x = best
    assert independent_star(w, x) == n
```
