```python
from itertools import product, combinations
import numpy as np

# Find a short, explicit menu of left-pair unions for the two cases
# where no single universal 4/6, 5/5, or 6/4 split worked.
sgn = np.array([-1 if c == "-" else 1 for c in "--++-++-+-"], dtype=np.int16)
mag = np.array(list(product((1, 2, 3), repeat=10)), dtype=np.int16)
N, full = len(mag), 1023
ALL = (1 << N) - 1
sub = [[0]]
for j in range(10):
    sub += [a + [x | (1 << j) for x in a] for a in sub]
assert all(a[-1] == s for s, a in enumerate(sub))

def fair_table(rows):
    F = np.empty((1024, N), dtype=bool)
    for lo in range(0, N, 256):
        r = rows[lo:lo+256]
        total = np.zeros((len(r), 1), dtype=np.int16)
        held, rep = total.copy(), total.copy()
        ok = np.ones_like(held, dtype=bool)
        for q in r.T:
            q = q[:, None]
            total += q
            held = np.concatenate((held, held + q), axis=1)
            rep = np.concatenate((np.maximum(rep, q), np.maximum(rep, -q)), axis=1)
            ok = np.tile(ok, (1, 2)) & (4*(held+rep) >= total)
        F[:, lo:lo+len(r)] = ok.T
    return F

def universal_pair(F, s):
    w = len(sub[s])
    b = np.packbits(F[sub[s]], axis=0, bitorder="little")
    a = np.unique(np.ascontiguousarray(b.T).view(f"<u{w//8}"))
    P = []
    while a.size:
        x = a[0]
        P.append(int(x))
        a = a[(a & x) != x]
    Q = [int(f"{x:0{w}b}"[::-1], 2) for x in P]
    return all(x & y for x in P for y in Q)

def small_menu(flip):
    rows = mag * sgn
    if flip:
        rows[:, 5] *= -1
    F = fair_table(rows)
    col = [int.from_bytes(b.tobytes(), "little")
           for b in np.packbits(F, axis=1, bitorder="little")]
    U = [s for s in range(1024) if 4 <= s.bit_count() <= 6 and universal_pair(F, s)]
    # For each group of third rows, try every actual fourth row.
    # A submask common to the third rows can be chosen after seeing row four.
    leaves, P = [], [(0, N, ())]
    while P:
        lo, hi, prefix = P.pop()
        common = F[:, lo:hi].all(axis=1)
        cov = []
        joint = 0
        for s in U:
            t = full ^ s
            c = 0
            for x in sub[t]:
                if common[x]:
                    c |= col[t ^ x]
            cov.append(c)
            joint |= c
        if joint == ALL:
            leaves.append((prefix, cov))
        else:
            assert hi > lo
            w = (hi - lo)//3
            P.extend((lo + d*w, lo + (d+1)*w, prefix+(d+1,)) for d in (2,1,0))
    def covers(menu):
        for _, cv in leaves:
            c = 0
            for j in menu:
                c |= cv[j]
            if c != ALL:
                return False
        return True
    menu = None
    for i, j in combinations(range(len(U)), 2):
        if covers((i, j)):
            menu = [i, j]
            break
    if menu is None:
        menu, rem = [], [ALL]*len(leaves)
        while any(rem):
            j = max(range(len(U)), key=lambda a: sum((r & cv[a]).bit_count()
                        for r, (_, cv) in zip(rem, leaves)))
            menu.append(j)
            rem = [r & ~cv[j] for r, (_, cv) in zip(rem, leaves)]
        for j in menu[::-1]:
            shorter = [i for i in menu if i != j]
            if covers(shorter):
                menu = shorter
    assert covers(menu)
    print("column 6", "-" if flip else "+", "universal left unions", len(U),
          "menu S", [U[j] for j in menu],
          "complements", [full ^ U[j] for j in menu], flush=True)
    for prefix, cv in leaves:
        c = 0
        misses = []
        for j in menu:
            c |= cv[j]
            misses.append(N - c.bit_count())
        print("  row 3 magnitude prefix", prefix, "row 4 counts still uncovered", misses)

for flip in (False, True):
    small_menu(flip)
```
