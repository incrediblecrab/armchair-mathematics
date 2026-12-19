```python
from pathlib import Path
import os

# Look for a nested task-local source of [12]; do not use the network.
root = Path.cwd().resolve()
hits = []
if root not in (Path(root.anchor), Path.home().resolve()):
    for base, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and
                   not (Path(base) / d).is_symlink()]
        for name in files:
            p = Path(base) / name
            if p.is_symlink() or not p.is_file():
                continue
            if any(s in name.lower() for s in ("zanello", "bergeron", "p2.17")):
                hits.append(str(p.relative_to(root)))
            elif p.suffix.lower() in (".tex", ".txt", ".bib", ".html") and p.stat().st_size <= 5_000_000:
                if b"zanello" in p.read_bytes().lower():
                    hits.append(str(p.relative_to(root)))
print("Task-local citation hits:", hits)

# Test a certificate using the result explicitly attributed to [12, Lemma 4]:
# equation (23). Orient the larger rectangle as (a*t,w), so d=t*w.
def first(factors, shift, m):
    """Coefficients of (1-q) q^shift prod G(r,s), through q^m."""
    v = [0] * (m + 1)
    if shift <= m:
        v[shift] = 1
    for r, s in factors:
        assert r >= 0 and s >= 0
        for h in range(1, r + 1):
            for k in range(shift + h, m + 1):
                v[k] += v[k-h]
            for k in range(m, shift + s + h - 1, -1):
                v[k] -= v[k-s-h]
    return [v[0]] + [v[k] - v[k-1] for k in range(1, m + 1)]

def koh(parts, w, m):
    shift = sum(x * (x-1) for x in parts)
    y = 0
    factors = []
    for j, (x, nxt) in enumerate(zip(parts, parts[1:] + (0,)), 1):
        y += x
        if x > nxt:
            factors.append((x-nxt, j*(w+2)-2*y))
    return first(factors, shift, m)

for a in (2, 3):
    rectangles = groups = coefficients = 0
    for t in range(1, 9):
        for w in range(a + 1, 17):
            d = t*w
            m = a*d//2
            step = a*(a-1)
            tail = first([(a, t*(w-2*(a-1)))], step*t, m)
            assert tail == koh((a,)*t, w, m)
            small = tail[:]
            selected = tail[:]
            for i in range(t):
                start = step*i
                z = d - 2*(a-1)*i
                target = first([(1, a*z)], start, m)
                if a == 3:
                    prod = first([(1,z-2),(1,2*z-2)], start+2, m)
                    assert [k for k,x in enumerate(prod) if x] == list(range(start+2, d+2*i+1))
                    target = [x+y for x,y in zip(target, prod)]
                supplied = koh((a,)*i + (1,)*(a*(t-i)), w, m)
                if a == 3:
                    for j in range(1,t-i+1):
                        parts = (3,)*i + (2,)*j + (1,)*(3*(t-i)-2*j)
                        term = koh(parts, w, m)
                        B = i*(w-4) + j*(w-2)
                        lo = start+2*j
                        assert min(term[lo:lo+B+1]) >= 1
                        supplied = [x+y for x,y in zip(supplied, term)]
                assert all(x >= y for x,y in zip(supplied,target)), (a,t,w,i)
                small = [x+y for x,y in zip(small,target)]
                selected = [x+y for x,y in zip(selected,supplied)]
                groups += 1
            assert small == first([(a,d)], 0, m)
            large = first([(a*t,w)], 0, m)
            assert all(x >= y >= z for x,y,z in zip(large,selected,small))
            rectangles += 1
            coefficients += m+1
    print("a, rectangles, KOH groups, certified left-half coefficients including k=0:",
          a, rectangles, groups, coefficients)
```
