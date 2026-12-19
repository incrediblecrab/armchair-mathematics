```python
import numpy as np

def screen(P, Q):
    n = P * Q
    # At (u,v,w), store the least fourth length needed for a certificate.
    need = np.full((n, n, n), n, dtype=np.int16)
    profiles = 0
    for A in range(0, n + 1, P):
        for B in range(0, n + 1, Q):
            for t in range(max(0, A + B - n), min(A, B) + 1):
                k = (n - A - B + t, A - t, B - t, t)  # 00,10,01,11
                if max(k) >= n:
                    continue
                profiles += 1
                for i, h in enumerate(k):
                    if h == 0:
                        continue
                    # A nonunit stride has period at most n/3. A unit
                    # stride covers C_n when h*(L_i-h) >= n-1.
                    r = list(k)
                    r[i] = max(n // 3 + 1, h + (n - 2) // h + 1)
                    if r[i] < n:
                        idx = tuple(r[:3])
                        need[idx] = min(int(need[idx]), r[3])

    for axis in range(3):
        np.minimum.accumulate(need, axis=axis, out=need)

    v, w = np.ogrid[:n, :n]
    total = missed = 0
    examples = []
    for u in range(n):
        z = 2*n - 1 - u - v - w
        valid = (0 <= z) & (z < n)
        fail = valid & (z < need[u])
        total += int(np.count_nonzero(valid))
        missed += int(np.count_nonzero(fail))
        for a, b in np.argwhere(fail)[:max(0, 5-len(examples))]:
            examples.append((u, int(a), int(b), int(z[a, b])))
    print(dict(P=P, Q=Q, n=n, profiles=profiles, ordered_lengths=total,
               certified_all_starts_and_strides=total-missed,
               unresolved=missed, examples=examples), flush=True)

for P, Q in [(3, 5), (9, 5), (3, 25), (27, 5), (9, 25)]:
    screen(P, Q)
```
