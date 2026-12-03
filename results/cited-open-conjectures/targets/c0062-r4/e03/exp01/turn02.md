```python
from collections import defaultdict
from functools import cache
from itertools import chain

# Sparse polynomials over Z in the independent variables q,t.
def add(dst, src, qshift=0, tshift=0, sign=1):
    for (a, b), c in src.items():
        key = (a + qshift, b + tshift)
        v = dst.get(key, 0) + sign*c
        if v:
            dst[key] = v
        else:
            dst.pop(key, None)

def factor(p, a, b):
    r = p.copy()
    add(r, p, a, b, -1)
    return r

@cache
def gaussian(n, i):
    if i == 0 or i == n:
        return {(0, 0): 1}
    r = gaussian(n-1, i-1).copy()
    add(r, gaussian(n-1, i), i)
    return r

def delta_numerator(m):
    j = m//2
    f = {}
    for i in range(j+1):
        p = gaussian(m, i)
        for h in chain(range(i), range(m-i)):
            p = factor(p, h, 1)
        if i == j:
            add(f, p)
        else:
            add(f, p, 0, j-i)
            add(f, p, 0, j-1-i, -1)
    return f

# Candidate positive formula: standardize a two-row HL Q-tableau by
# increasing column within each equal label. U=upper row, D=lower row.
# Before specializing q=t^k, clear one (1-t) per gap and one at the end.
def path_numerator(m):
    B = m//2
    A = m-B
    states = {(1, 0, 'U'): {(0, 0): 1}}
    for i in range(1, m):
        s = m-i
        nxt = defaultdict(dict)
        for (u, d, last), p in states.items():
            for step in ('U', 'D'):
                a = u + (step == 'U')
                b = d + (step == 'D')
                if a > A or b > B or b > a:
                    continue
                out = nxt[a, b, step]
                if step == last:               # (1-t q^s)
                    add(out, p)
                    add(out, p, s, 1, -1)
                elif last == 'U':              # q^s (1-t)
                    add(out, p, s)
                    add(out, p, s, 1, -1)
                elif u == d:                   # (1-t^2 q^s)
                    add(out, p)
                    add(out, p, s, 2, -1)
                else:                          # (1-t)
                    add(out, p)
                    add(out, p, 0, 1, -1)
        states = nxt
    out = {}
    for p in states.values():
        add(out, p)
    return factor(out, 0, 2 if A == B else 1)

total = 0
for m in range(2, 31):
    f = delta_numerator(m)
    g = path_numerator(m)
    if f != g:
        key = min(key for key in f.keys() | g.keys() if f.get(key, 0) != g.get(key, 0))
        print("MISMATCH m,(q-degree,t-degree),Delta,path:", m, key, f.get(key,0), g.get(key,0))
        break
    total += len(f)
    if m in (5, 6, 15, 16, 29, 30):
        print("m, nonzero bivariate coefficients, q-degree, t-degree:",
              m, len(f), max(a for a,b in f), max(b for a,b in f), flush=True)
else:
    print("Exact bivariate identities for every m=2..30; total nonzero coefficients:", total)
```
