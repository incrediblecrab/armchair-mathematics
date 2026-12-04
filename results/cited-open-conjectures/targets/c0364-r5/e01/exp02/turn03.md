```python
from collections import Counter
from itertools import product

def unit_tableaux(b, g, d, ell, w):
    a = b + g
    p, q, r = a-1+d, a-1-d-ell, b+ell
    s = p-1 if w else p+1
    lam = (s+3, 3, 2, 1, 0)
    nu = tuple(x+y for x, y in zip(lam, (1, p, q, r, 1)))
    out = set()
    for u, v, i, z in product(range(2), repeat=4):
        ones3, twos3 = 1+p-u+i, u+q-i-z
        counts = ((1, 0, 0), (p-u, u, 0), (i, q-i-z, z),
                  (a-ones3, a-v-twos3, b-1+v-z), (0, v, 1-v))
        if min(min(row) for row in counts) < 0:
            continue
        rows = [tuple(k for k, n in enumerate(row) for _ in range(n))
                for row in counts]
        if any(rows[j-1][c-lam[j-1]-1] >= rows[j][c-lam[j]-1]
               for j in range(1, 5)
               for c in range(lam[j-1]+1, nu[j]+1)):
            continue
        used = [0, 0, 0]
        for k in (k for row in rows for k in reversed(row)):
            used[k] += 1
            if not used[0] >= used[1] >= used[2]:
                break
        else:
            assert used == [a, a, b]
            out.add((u, v, i, z))
    return out

# Each map is an affine parametrization by 0 <= t <= k <= M.
def template(b, g, d, ell, w):
    if (d, ell, w) == (0, -1, 0) and b >= 2:
        return "A", lambda m,t,k: (k, t, k, k)
    if (d, ell, w) == (0, 0, 1) and b == g == 1:
        return "B", lambda m,t,k: (m, k, m-t, t)
    if (d, ell, w) == (0, 1, 1) and g == 2:
        return "C", lambda m,t,k: (m, k, m-t, 0)
    if (d, ell) == (1, -1) and b >= 2:
        return "D", lambda m,t,k: (m, t, 0, k)
    if (d, ell) == (1, 0) and g >= 2:
        return "E", lambda m,t,k: (m, k, 0, t)
    return None

hist = Counter()
corners = {}
tested = 0
for b,g,d,ell in product(range(1,7), range(1,7), range(-2,2), range(-3,3)):
    a = b+g
    p,q,r = a-1+d, a-1-d-ell, b+ell
    if min(p,q,r) < 0 or q > p+1 or r > q+1:
        continue
    for w in range(min(1,p)+1):
        tested += 1
        args = b,g,d,ell,w
        pts = unit_tableaux(*args)
        model = template(*args)
        assert (len(pts) == 3) == (model is not None), (args, pts, model)
        if model is not None:
            name, f = model
            assert pts == {f(1,0,0), f(1,0,1), f(1,1,1)}, (args, pts)
            hist[name] += 1
            corners[name] = sorted(pts)
print("All finite representatives classified by direct LR tableaux:", tested)
for name in sorted(hist):
    print(name, "representatives:", hist[name], "triangle corners:", corners[name])
```
