```python
from itertools import combinations as C
from math import comb, gcd, isqrt
from collections import Counter
import numpy as np

def square(x):
    return x >= 0 and isqrt(x)**2 == x

def mask(P):
    return sum(1 << x for x in P)

def rank(P):
    return sum(comb(x, j) for j, x in enumerate(P, 1))

# A flag means that this subset has a complete list, possibly empty.
complete = {k: np.zeros(comb(35, k), dtype=bool) for k in range(4, 8)}
slopes = set()

def place(P, solutions):
    k, d = len(P), P[-1]
    for h in range(1, 34 // d + 1):
        for t in (range(35 - h*d) if k < 7 else (0,)):
            J = tuple(t + h*i for i in P)
            complete[k][rank(J)] = True
            for D, A in solutions:
                # The progression at t+h*i is proportional to A+D*i.
                # Recover the globally coprime pair at normalized index zero.
                b = h*A - t*D
                g = gcd(D, b)
                if square(b // g):
                    slopes.add((D // g, b // g))

for P in [(0,1,2,3), (0,1,3,4), (0,1,4,5), (0,2,3,5), (0,1,5,6),
          (0,1,2,4,7), (0,1,4,7,8), (0,1,2,9,11)]:
    for J in {P, tuple(P[-1]-i for i in reversed(P))}:
        place(J, ())

# G-J/X Table 2, using only complete rows; the first hit of each
# tested subprogression is at its index zero. If k exceeds Q, list is empty.
rows = {
    8: [(24,1)], 9: [(24,1),(120,1)], 10: [(24,1),(120,1)],
    13: [(24,1)], 14: [(24,1)], 15: [(24,1),(24,25),(120,1)],
    16: [(24,1)], 17: [(24,1)], 18: [(24,1)],
    19: [(24,1),(120,49)], 20: [(24,1),(120,49)],
    21: [(24,1),(120,49),(120,1)],
    22: [(24,1),(120,49),(120,1),(24,25),(8,1)]
}
for k, first, last in [(5,8,10), (6,13,15), (7,16,22)]:
    for n in range(k, last+1):
        opts = rows[n] if n >= first else []
        hits = [(D,A,mask(i for i in range(n) if square(A+D*i))) for D,A in opts]
        for inner in C(range(1,n-1),k-2):
            P = (0,)+inner+(n-1,)
            if gcd(*P) != 1:
                continue  # placed from its compressed shape
            m = mask(P)
            place(P, [(D,A) for D,A,H in hits if H & m == m])

# Also recover explicit, not necessarily exhaustive, slopes from Remark 9.
from_complete = set(slopes)
for b,c,d in C(range(1,35),3):
    A = ((b+c-d)**2 - 4*b*c)**2
    D = 8*(b+c-d)*(b-c-d)*(b-c+d)
    if not D:
        continue
    if D < 0:
        A,D = A+d*D,-D
    for t in range(35-d):
        B = A-t*D
        g = gcd(B,D)
        if square(B//g):
            slopes.add((D//g,B//g))

bench = [(i,isqrt(1+24*i)) for i in range(70) if square(1+24*i)]
assert len(bench) == 13
print("benchmark (index,root):", bench)
print("unique primitive slope/start pairs from complete anchors; with Remark 9:",
      len(from_complete),len(slopes))

realized = set()
best_hist, winners = Counter(), []
best_seen = 0
for q,a in sorted(slopes):
    H = [i for i in range(-63,70) if square(a+q*i)]
    inside = [i for i in H if 1 <= i <= 34]
    if len(inside) < 6:
        continue
    windows = {s: [i for i in H if s <= i < s+70] for s in range(-63,1)}
    by_span = {}
    for six in C(inside,6):
        d = six[-1]
        if d not in by_span:
            by_span[d] = max((len(windows[s]),s) for s in range(d-69,1))
        n,s = by_span[d]
        best_seen = max(best_seen,n)
        best_hist[n] += 1
        realized.add(rank((0,)+six))
        if n >= 14 and len(winners) < 3:
            cert = [(i-s,isqrt(a+q*i)) for i in windows[s][:14]]
            assert all(a+s*q+j*q == r*r for j,r in cert)
            winners.append((70,q,a+s*q,cert))
print("distinct realized seven-patterns:", len(realized))
print("best 70-window count per (recovered pair, seven-pattern):",sorted(best_hist.items()))
print("maximum:",best_seen,"wins:",winners)

# Enumerate all C(34,6) normalized patterns in both orientations; colex
# tables let all contained anchors be checked without a slope-height bound.
T = np.array([[comb(i,j) for i in range(35)] for j in range(8)], dtype=np.int32)
real = np.zeros(comb(35,7),dtype=bool)
real[list(realized)] = True
settled = np.zeros_like(real)
total = solved = solved_real = 0
unresolved_examples = []
for d in range(6,35):
    inner = np.array(list(C(range(1,d),5)),dtype=np.uint8)
    P = np.empty((len(inner),7),dtype=np.uint8)
    P[:,0], P[:,1:6], P[:,6] = 0,inner,d
    terms = {(j,i):T[j,P[:,i]] for j in range(1,8) for i in range(j-1,7)}
    covered = np.zeros(len(P),dtype=bool)
    for k in range(4,8):
        for ix in C(range(7),k):
            r = sum(terms[j,i] for j,i in enumerate(ix,1))
            covered |= complete[k][r]
    r7 = sum(terms[i+1,i] for i in range(7))
    settled[r7] = covered
    total += len(P)
    solved += int(covered.sum())
    solved_real += int((covered & real[r7]).sum())
    if len(unresolved_examples) < 4:
        unresolved_examples.extend(map(tuple,P[~covered][:4-len(unresolved_examples)].tolist()))
assert total == comb(34,6)
print("total, complete-anchor covered, covered and realized, not covered:",
      total,solved,solved_real,total-solved)
print("first uncovered examples:", unresolved_examples)

# Start the modular extension test with the supplied p=59 infinity-disk
# witness, only on affine copies of its actual sextet.
F = (0,6,15,21,22,23)
sevens = set()
for shape in (F,tuple(23-i for i in reversed(F))):
    for t in range(12):
        J = {t+i for i in shape}
        for e in set(range(35))-J:
            P = tuple(sorted(J|{e}))
            if P[0] == 0 and not settled[rank(P)]:
                sevens.add(P)
p = 59
qr = {i*i % p for i in range(1,p)}
signs = [qr|{0}, set(range(p))-qr]
stats = Counter()
examples = {}
for P in sorted(sevens):
    choices = [(s,R) for R in signs for s in range(p)
               if all((s+i)%p in R for i in P)]
    best = 0
    for s,R in choices:
        for start in range(P[-1]-69,1):
            best = max(best,sum((s+i)%p in R for i in range(start,start+70)))
    stats[bool(best >= 14)] += 1
    examples.setdefault(bool(best >= 14),(P,len(choices),best))
print("uncovered sevens containing the supplied disk sextet:",len(sevens))
print("p=59 extension survives (False means excluded):",dict(stats))
print("examples (pattern, compatible signed translates, max allowed positions):",examples)
```
