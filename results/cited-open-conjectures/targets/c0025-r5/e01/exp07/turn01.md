```python
from fractions import Fraction
from math import factorial

def scan(k, N):
    # Bit i of B means some previously exposed cycles have total length i.
    # States in which k is reachable contribute zero and are not stored.
    target = 1 << k
    todo, seen, edges = [1], {1}, {}
    while todo:
        B = todo.pop()
        out = []
        for j in range(1, k):
            shifted = B << j
            if shifted & target:
                continue
            C = B | (shifted & (target - 1))
            out.append((j, C))
            if C not in seen:
                seen.add(C)
                todo.append(C)
        edges[B] = out

    # Store N! times the even and odd completion probabilities. All divisions
    # are exact since m! divides N! for every subproblem on m letters.
    scale = factorial(N)
    rows = {}
    for B in sorted(seen, reverse=True):
        e, o = [scale] + [0]*N, [0]*(N+1)
        rows[B] = e, o
        children = [(j, *rows[C][::1 if j % 2 else -1])
                    for j, C in edges[B]]
        te = to = 0
        for m in range(1, N+1):
            # For j>k the mask is unchanged. Increasing m by one shifts
            # each old long-cycle term by one in j, reversing its parity.
            if m > k:
                r = m-k-1
                te, to = to, te
                if k % 2:
                    te += o[r]
                    to += e[r]
                else:
                    te += e[r]
                    to += o[r]
            a, b = te, to
            for j, ce, co in children:
                if j > m:
                    break
                a += ce[m-j]
                b += co[m-j]
            e[m], re = divmod(a, m)
            o[m], ro = divmod(b, m)
            assert re == ro == 0

    result = []
    for n in range(max(5, 325*k//89 + 1), N+1):
        D, rem = divmod(rows[1][0][n] * factorial(n), scale)
        assert rem == 0
        delta = Fraction(D, factorial(n)//2)
        if (n,k) == (9,2):
            assert delta == Fraction(2789,6480)
            print("checkpoint", n, k, D, factorial(n)//2, delta)
        if 650*D < 89*factorial(n):
            print("COUNTEREXAMPLE", n, k, D, factorial(n), delta)
        result.append((delta, n, k, D))
    return result

overall = []
for k in range(2, 20):
    N = 200 if k <= 6 else 120 if k <= 12 else 76
    data = scan(k, N)
    best = min(data)
    overall.extend(data)
    print("k, n interval, minimizing n, minimum, endpoint:",
          k, (data[0][1], N), best[1], str(best[0]), round(float(data[-1][0]), 8),
          flush=True)
v, n, k, D = min(overall)
print("GLOBAL: pairs, n, k, D, group order, delta, gap:",
      len(overall), n, k, D, factorial(n)//2, v, v-Fraction(89,325))
```
