```python
from math import factorial
import sys

sys.set_int_max_str_digits(0)
lo, hi = 51, 60
fact = [factorial(n) for n in range(hi + 1)]
rows = {n: [0] * (n + 2) for n in range(lo, hi + 1)}
shapes = dict.fromkeys(rows, 0)

def enumerate_shapes(m, offsets, hooks):
    # Prepend a row of length k. Hooks below it do not change.
    # In old column j (zero-based), the new hook is k + height[j] - j.
    w = len(offsets)
    for k in range(max(1, w), hi - m + 1):
        n = m + k
        can_extend = n + k <= hi
        if n < lo and not can_extend:
            continue
        top = fact[k - w]
        for offset in offsets:
            top *= k + offset
        new_hooks = hooks * top
        if n >= lo:
            f, rem = divmod(fact[n], new_hooks)
            assert rem == 0
            rows[n][k] += f * f
            shapes[n] += 1
        if can_extend:
            new_offsets = tuple(x + 1 for x in offsets) + tuple(
                1 - j for j in range(w, k)
            )
            enumerate_shapes(n, new_offsets, new_hooks)

enumerate_shapes(0, (), 1)

partitions = [1] + [0] * hi
for part in range(1, hi + 1):
    for n in range(part, hi + 1):
        partitions[n] += partitions[n - part]

for n, row in rows.items():
    assert shapes[n] == partitions[n] and sum(row) == fact[n]
    assert row[1] == row[n] == 1
    a = row
    history = []
    for depth in range(13):
        bad = 0
        worst = None
        b = [0] * (n + 2)
        for k in range(1, n + 1):
            s = a[k] ** 2
            p = a[k - 1] * a[k + 1]
            u = 2*s - 3*p
            bad += (u < 0 or u*u < 5*p*p)
            if p and (worst is None or s * worst[1] < worst[0] * p):
                worst = (s, p, k)
            b[k] = s - p
        s, p, k = worst
        history.append((bad, k, 1000*s // p))
        if not bad:
            status = f"certified at depth {depth}"
            break
        if depth == 12:
            status = "nonnegative through depth 12 only"
            break
        k = next((i for i in range(1, n + 1) if b[i] < 0), None)
        if k is not None:
            print("COUNTEREXAMPLE n,k,depth:", n, k, depth + 1)
            print("preceding triple:", *a[k-1:k+2])
            print("negative entry:", b[k])
            break
        a = b
    else:
        raise AssertionError("unreachable")
    if k is not None and depth < 12 and bad and b[k] < 0:
        break
    print(n, "shapes:", shapes[n], "sum=n!: yes;", status,
          "; (failing indices, weakest k, floor(1000*min(s/p))) by depth:",
          history, flush=True)
```
