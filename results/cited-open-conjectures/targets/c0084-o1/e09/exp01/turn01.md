```python
from collections import Counter

# Integral Cartan realization: edge products ab=1, bc=2, ac=8.
A = ((2, -1, -2), (-1, 2, -1), (-4, -2, 2))
E = tuple(int(i == j) for i in range(3) for j in range(3))
S = [tuple(int(i == j) - (A[r][j] if i == r else 0)
           for i in range(3) for j in range(3)) for r in range(3)]

def mul(X, Y):
    a,b,c,d,e,f,g,h,i = X
    j,k,l,m,n,o,p,q,r = Y
    return (a*j+b*m+c*p, a*k+b*n+c*q, a*l+b*o+c*r,
            d*j+e*m+f*p, d*k+e*n+f*q, d*l+e*o+f*r,
            g*j+h*m+i*p, g*k+h*n+i*q, g*l+h*o+i*r)

M, words, index, right = [E], [()], {E: 0}, []
for v, P in enumerate(words):
    if len(P) == 12:
        break
    row = []
    for s in range(3):
        B = mul(M[v], S[s])
        if B not in index:
            index[B] = len(M)
            M.append(B)
            words.append(P + (s,))
        row.append(index[B])
    right.append(row)

length = list(map(len, words))
sphere = [length.count(n) for n in range(13)]
growth = []
numerator = [1, 3, 5, 6, 5, 3, 1]
for n in range(13):
    growth.append((numerator[n] if n < len(numerator) else 0) +
                  sum(c * growth[n-k] for k,c in ((2,1),(3,2),(4,2),(5,1)) if n >= k))
assert sphere == growth and sum(sphere) == 3669
print("tops by length:", sphere, flush=True)

def evaluate(P):
    u = 0
    for s in P:
        u = right[u][s]
    return u

def name(u):
    return ''.join("abc"[s] for s in words[u]) or "e"

inverse = [M[evaluate(reversed(P))] for P in words]
down, lower_covers = [], []
for P in words:
    D = {evaluate(P[:i] + P[i+1:]) for i in range(len(P))}
    assert len(D) == len(P) and all(length[u] < len(P) for u in D)
    down.append(D)
    lower_covers.append([u for u in D if length[u] == len(P)-1])

fields = ("tops", "corank5_pairs", "all_zero_starts", "positive_corank3_seeds",
          "distinct_targeted_starts", "targeted_positive", "targeted_zero")
rows = [Counter() for _ in sphere]
hist = [Counter() for _ in sphere]
involution_checks = Counter()
first_witness = None
first_detected = None

for w, P in enumerate(words):
    n = len(P)
    cap = min(n, 5)
    # Subword criterion, independent of the lists of deletion edges.
    interval = {0}
    for s in P:
        interval |= {right[u][s] for u in interval}
    levels = [set() for _ in range(cap + 1)]
    for u in interval:
        if n - length[u] <= cap:
            levels[n - length[u]].add(u)

    # In the dihedral amalgam an odd element is a reflection iff it is
    # an involution. Compare w u^-1 with its inverse using exact integers.
    for k in range(1, cap + 1, 2):
        for u in levels[k]:
            involution = mul(M[w], inverse[u]) == mul(M[u], inverse[w])
            assert involution == (u in down[w]), (name(w), name(u))
        involution_checks[k] += len(levels[k])

    star = {u: [] for level in levels for u in level}
    for level in levels[:-1]:
        for v in level:
            for u in down[v]:
                if n - length[u] <= cap:
                    star[u].append(v)
    defect = {u: len(V) - (n - length[u]) for u,V in star.items()}
    assert min(defect.values()) >= 0
    assert all(defect[u] == 0 for level in levels[:3] for u in level)
    if n < 5:
        continue

    seeds = {z for z in levels[3]
             if sum(length[v] == length[z]+1 for v in star[z]) + (z in down[w]) > 3}
    assert seeds == {z for z in levels[3] if defect[z] > 0}
    starts = {}
    for z in sorted(seeds):
        for y in sorted(lower_covers[z]):
            for x in lower_covers[y]:
                starts.setdefault(x, (y, z))
    row = rows[n]
    row.update(tops=1, corank5_pairs=len(levels[5]),
               all_zero_starts=sum(defect[x] == 0 for x in levels[5]),
               positive_corank3_seeds=len(seeds), distinct_targeted_starts=len(starts))
    for x, (y, z) in sorted(starts.items()):
        if defect[x] > 0:
            row["targeted_positive"] += 1
            continue
        row["targeted_zero"] += 1
        detectors = sorted(v for v in star[x] if defect[v] > 0)
        assert all(length[v] == length[x]+1 for v in detectors)
        hist[n][len(detectors)] += 1
        if detectors and first_detected is None:
            first_detected = dict(w=name(w), x=name(x), z=name(z), qz=defect[z],
                                  upward_star=[(name(v), defect[v]) for v in sorted(star[x])])
        if not detectors and first_witness is None:
            def profile(u):
                return dict(word=name(u), length=length[u], q=defect[u],
                            upward=[(name(v), length[v]-length[u]) for v in sorted(star[u])])
            first_witness = dict(w=name(w), chain=list(map(name, (x,y,z))),
                                 profiles=[profile(u) for u in [x,z] + sorted(star[x])])

print("columns:", *fields, "histogram(#positive covers -> #targeted zero starts)")
for n in range(5, 13):
    print(n, *(rows[n][f] for f in fields), dict(sorted(hist[n].items())))
total, H = sum(rows, Counter()), sum(hist, Counter())
assert total["distinct_targeted_starts"] == total["targeted_positive"] + total["targeted_zero"]
assert sum(H.values()) == total["targeted_zero"]
print("total:", *(total[f] for f in fields), {k:H[k] for k in sorted({0} | set(H))})
print("independent involution comparisons by rank gap:", dict(sorted(involution_checks.items())))
print("first detected example (star entries are word, defect):", first_detected)
print("first counterexample:", first_witness)
```
