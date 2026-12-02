```python
from collections import Counter
from functools import cache
from itertools import combinations

e = (1, 2, 3, 4)
x = (2, 1, 4, 3)
u = (-1, 1, 4, 6)
U = (6, 5, 7, -8)
pairs = tuple(combinations(range(4), 2))

def right(p, s):
    a, b, c, d = p
    return ((d-4, b, c, a+4), (b, a, c, d),
            (a, c, b, d), (a, b, d, c))[s]

def left(p, s):
    return tuple(a + int((a-s) % 4 == 0) - int((a-s) % 4 == 1) for a in p)

def length(p):
    return sum(abs((p[j]-p[i]) // 4) for i, j in pairs)

def maximal(p):
    return p[0] > p[1] and p[2] > p[3]

word = {e: ()}
levels = [[e]]
for L in range(1, 21):
    level = []
    for p in levels[-1]:
        for s in range(4):
            y = right(p, s)
            if y not in word:
                word[y] = word[p] + (s,)
                level.append(y)
    levels.append(level)
assert all(length(p) == len(w) for p, w in word.items())

def ideal(v):
    D = {e}
    for s in word[v]:
        D.update({right(p, s) for p in D})
    return D

low = min(min(p) for p in word)
high = max(max(p) for p in word)

@cache
def adjacent(p):
    # A left affine transposition swaps two value residues. Its entire
    # effect on the window is (p_i,p_j) -> (p_j+4k,p_i-4k).
    out = set()
    for i, j in pairs:
        for k in range(-((p[j]-low)//4), (high-p[j])//4 + 1):
            y = list(p)
            y[i], y[j] = p[j]+4*k, p[i]-4*k
            y = tuple(y)
            if y in word:
                out.add(y)
    return frozenset(out)

DU = ideal(U)
assert length(U) == 13 and x in ideal(u) and u in DU
base = {p: adjacent(p) & DU for p in (x, u)}
assert (len(base[x]), len(base[u])) == (13, 14)
print("Calibration: lengths x,u,U =", tuple(map(length, (x,u,U))),
      "; d_U(x),d_U(u) =", (len(base[x]), len(base[u])))

def rank_le(p, v):
    for cutoff in range(1, 5):
        a, b = [tuple(z[i] + 4*((cutoff-i-1)//4) for i in range(4))
                for z in (p, v)]
        # Above the maximum both counts vanish. Below the minimum both
        # agree, since a and b each contain all residues and have equal sum.
        for q in range(min(a+b), max(a+b)+1):
            def r(z):
                return sum(max(0, (m-q)//4+1) for m in z)
            if r(a) > r(b):
                return False
    return True

for L in range(15, 21):
    h = L-13
    ndesc = 0
    hist = Counter()
    best = None
    survivors = failures = 0
    for v in levels[L]:
        if not maximal(v) or not all(length(left(v,s)) < L for s in (0,2)):
            continue
        ndesc += 1
        D = ideal(v)
        if U not in D:
            continue
        nx, nu = adjacent(x) & D, adjacent(u) & D
        assert base[x] <= nx and base[u] <= nu
        gx, gu = len(nx-base[x]), len(nu-base[u])
        qx, qu = len(nx)-L, len(nu)-L
        hist[qx,qu] += 1
        miss = (qx, -qu, v, gx, gu)
        if best is None or miss < best:
            best = miss
        if gx != h or gu < h:
            continue
        survivors += 1
        ys = sorted((y for y in nx if maximal(y) and length(y) > length(x)),
                    key=lambda y: (length(y), y))
        rows = [(y, length(y), len(adjacent(y) & D)) for y in ys]
        assert all(left(x,s) in ys and len(adjacent(left(x,s)) & D) == L
                   for s in (0,2))
        failure = all(d == L for y,l,d in rows)
        print("SURVIVOR", v, "word", ''.join(map(str,word[v])),
              "L,h,Gx,Gu,dx,du", (L,h,gx,gu,len(nx),len(nu)),
              "eligible (window,length,degree)", rows, "counterexample", failure)
        if failure:
            failures += 1
            assert D == {p for p in word if length(p) <= L and rank_le(p,v)}
            assert rank_le(x,u) and rank_le(u,v)
            for p in (x, u, *ys):
                counts = []
                for i,j in pairs:
                    counts.append(sum(
                        all(y[a] == p[a] for a in range(4) if a not in (i,j))
                        and (y[i]-p[j]) % 4 == 0 and y[j] == p[i]+p[j]-y[i]
                        for y in D))
                assert sum(counts) == len(adjacent(p) & D)
                print("CERT", p, "degrees by position pairs 12,13,14,23,24,34:", counts)
    print("L", L, "all,descent-filter,above-U,zero-at-x,survivors,failures",
          (len(levels[L]), ndesc, sum(hist.values()),
           sum(n for (qx,qu),n in hist.items() if qx == 0), survivors, failures))
    print("  (q_v(x),q_v(u)):multiplicity", sorted(hist.items()))
    if best is not None:
        qx, negqu, v, gx, gu = best
        print("  minimum qx, then maximum qu:", v, "G =", (gx,gu), "q =", (qx,-negqu))
```
