```python
from collections import defaultdict
from math import comb
from fractions import Fraction

def C(k):
    return comb(2*k, k) // (k+1)

def cross(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b

def experiment(n, q):
    # q is the residue with zero length-3 weight.
    chords = []
    for i in range(n):
        for d, w in ((2, (2,0,1,0)[i % 4]), (3, int(i % 4 != q))):
            if w:
                chords.append((tuple(sorted((i, (i+d) % n))), w))
    ear = (0, 2)
    S = 1 + sum(w for e, w in chords)
    adj = [sum(1 << j for j, (f, _) in enumerate(chords) if cross(e, f))
           for e, _ in chords]

    # Bit (u*S+r)*S+b records base scores r,b and boosted-ear indicator u.
    # By swapping colors, the boosted ear can be restricted to red or unused.
    states = {(0, 0): 1}
    for t, (e, w) in enumerate(chords):
        future = ~((1 << (t+1)) - 1)
        keep = sum(1 << j for j in range(t+1) if adj[j] & future)
        bit = (1 << t) & keep
        nxt = defaultdict(int)
        for (red, blue), scores in states.items():
            r, b = red & keep, blue & keep
            nxt[r, b] |= scores
            if not (red & adj[t]):
                nxt[r | bit, b] |= scores << ((w + S*(e == ear))*S)
            if e != ear and not (blue & adj[t]):
                nxt[r, b | bit] |= scores << w
        states = nxt
    assert set(states) == {(0, 0)}
    scores = states[0, 0]
    assert scores >> (2*S*S) == 0
    frontier = []
    for u in range(2):
        for r in range(S):
            row = (scores >> ((u*S+r)*S)) & ((1 << S)-1)
            if row:
                frontier.append((u, r, row.bit_length()-1))
    M = [max(min(r + u*h, b) for u, r, b in frontier) for h in range(1, 9)]

    # Pack the score-generating polynomial in base 2**width.
    # No coefficient can exceed C(n-2), so addition and convolution are exact.
    width = C(n-2).bit_length()
    ew = {e: w + S*(e == ear) for e, w in chords}
    poly = {(i, i+1): 1 for i in range(n-1)}
    for d in range(2, n):
        for i in range(n-d):
            j = i+d
            p = sum(poly[i,k] * poly[k,j] for k in range(i+1, j))
            poly[i,j] = p << (width * ew.get((i,j), 0))
    p = poly[0,n-1]
    assert p >> (2*S*width) == 0
    hist = [[(p >> (width*(u*S+r))) & ((1 << width)-1) for r in range(S)]
            for u in range(2)]
    assert sum(hist[1]) == C(n-3)
    assert sum(map(sum, hist)) == C(n-2)
    assert sum(r*c for row in hist for r,c in enumerate(row)) == sum(
        w*C(b-a-1)*C(n-(b-a)-1) for (a,b),w in chords)

    sizes, outside = [], []
    for h, m in enumerate(M, 1):
        outside.append(sum(hist[0][m+1:]))
        sizes.append(outside[-1] + sum(hist[1][max(0,m-h+1):]))
    return M, sizes, outside

for n in (16, 20, 24):
    results = [experiment(n, q) for q in range(4)]
    # Reflection i -> 2-i fixes the boosted ear and sends q to 3-q.
    assert results[0] == results[3] and results[1] == results[2]
    print(f"n={n} star={C(n-3)}; columns h=1,...,8")
    for q in (0, 1):
        m, sizes, outside = results[q]
        print(f"  q={q},{3-q} M={m} sizes={sizes}")
    best = max(v for _, sizes, _ in results for v in sizes)
    winners = [(q, h, m[h-1], outside[h-1])
               for q, (m, sizes, outside) in enumerate(results)
               for h, v in enumerate(sizes, 1) if v == best]
    print("  best/star =", Fraction(best, C(n-3)),
          " best (q,h,M,count without boosted ear) =", winners, flush=True)
```
