```python
from collections import Counter
from math import comb

def shapes(a, b, s, p, r):
    q = 2*a + b - 2 - p - r
    lam = (s+3, 3, 2, 1, 0)
    nu = tuple(x+y for x, y in zip(lam, (1, p, q, r, 1)))
    return lam, (a, a, b), nu

def F(a, b, s, p, r, m):
    A, B, S, T, Q, H = (m*t for t in (a, b, s, p, 2*a+b-2-p-r, r))
    total = 0
    for u in range(max(0, T-S), min(m, T)+1):
        h = m+T-u                         # cumulative ones after row 2
        for v in range(m+1):
            D, E = A-v, B-m+v             # cumulative twos and threes after row 4
            for i in range(max(0, D-h), min(m, A-h)+1):
                # Row 3 has (i, Q-i-z, z) copies of the three letters.
                lo = max(0, Q-m-T+u, Q+u-i-h, Q+u-i-D)
                hi = min(u, Q-i, E, Q+u-i-E, m+i-H+E, m+Q-H)
                total += max(0, hi-lo+1)
    return total

def cell_count(a, b, s, p, r, m):
    lam, mu, nu = shapes(a, b, s, p, r)
    cells = [(j, k) for j in range(5)
             for k in range(m*nu[j], m*lam[j], -1)]
    used, target, filled = [0]*3, [m*n for n in mu], {}
    def visit(t):
        if t == len(cells):
            return int(used == target)
        j, k = cells[t]
        low, high = filled.get((j-1,k), -1)+1, filled.get((j,k+1), 2)
        result = 0
        for letter in range(low, high+1):
            if used[letter] == target[letter]:
                continue
            if letter and used[letter] == used[letter-1]:
                continue
            filled[j,k] = letter
            used[letter] += 1
            result += visit(t+1)
            used[letter] -= 1
            del filled[j,k]
        return result
    return visit(0)

def search():
    hist, examples, offsets = Counter(), {}, Counter()
    tested = crosschecks = 0
    for a in range(2, 13):
        for b in range(1, a):
            n = 2*a+b-2
            for p in range(n+1):
                for r in range(n-p+1):
                    q = n-p-r
                    if q > p+1 or r > q+1:
                        continue
                    # For s >= p the first and second skew rows do not overlap.
                    for s in range(max(0,p-1), p+2):
                        if (s,p,r) == (a-1,a-1,b):
                            continue
                        par = (a,b,s,p,r)
                        tested += 1
                        c = F(*par, 1)
                        if a <= 4:
                            for m in (1,2):
                                f, g = F(*par,m), cell_count(*par,m)
                                assert f == g, (par,m,f,g)
                                crosschecks += 1
                        if c != 3:
                            continue
                        seq = (c,) + tuple(F(*par,m) for m in range(2,7))
                        hist[seq] += 1
                        offsets[p-a+1,r-b] += 1
                        examples.setdefault(seq, (par,shapes(*par)))
                        if seq not in (tuple(2*m+1 for m in range(1,7)),
                                       tuple(comb(m+2,2) for m in range(1,7))):
                            print("CANDIDATE", par, shapes(*par), seq, flush=True)
                            return
    print("valid off-slice tuples:", tested, "independent cell counts:", crosschecks)
    print("F(1)=3 sequences and frequencies:", sorted(hist.items()))
    print("first examples (a,b,s,p,r), partitions:", examples)
    print("offsets (p-a+1,r-b) among hits:", sorted(offsets.items()))

search()
```
