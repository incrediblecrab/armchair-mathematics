```python
import numpy as np

def screen(n):
    d = n // 2
    count, first = 0, None
    for start in range(0, 1 << (n-1), 8192):
        ids = np.arange(start, min(start+8192, 1 << (n-1)), dtype=np.uint32)
        c = (1 + ((ids[None, :] >> np.arange(n-1, dtype=np.uint32)[:, None]) & 1)).astype(np.int8)

        def path(edges):
            prev = np.zeros((d+1, len(ids)), dtype=np.int8)
            prev[0] = 1
            cur = prev.copy()
            for e in edges:
                nxt = cur.copy()
                nxt[1:] = (cur[1:] + e * prev[:-1]) % 3
                prev, cur = cur, nxt
            return cur

        # Omit edge n, or use it and omit its two neighbors. Its weight is 1.
        residual = (path(c)[1:] + path(c[1:-1])[:-1]) % 3
        for i in np.flatnonzero(~residual.any(axis=0)):
            word = tuple(map(int, c[:, i])) + (1,)
            verify3(word)
            count += 1
            if first is None:
                first = ''.join(map(str, word))
    return count, first

def verify3(c):
    n = len(c)
    k = 2*n-4
    w = [1]
    for e in c[:-1]:
        w.append(pow(e*w[-1] % 3, -1, 3))
    if n & 1:
        h = pow(c[-1]*w[-1]*w[0] % 3, -1, 3)
        tail = [a*(h if j%2 == 0 else pow(h,-1,3)) % 3 for j,a in enumerate(w)]
    else:
        assert (1+c[-1]*w[-1]*w[0]) % 3 == 0
        tail = [-a % 3 for a in w]
    l, r = [0]*(k+1), [0]*(k+1)
    left, right = [], []
    for j,a in enumerate(w+tail):
        side, other, seen = (r,l,right) if j%2 else (l,r,left)
        side[0] = (side[0]+a) % 3
        for i in range(2,k+1):
            rhs = r[0]*l[i-2] if i%4 >= 2 else l[0]*r[i-2]
            side[i] = (rhs-other[i]) % 3
            if i == 2:
                l[1] = l[2]
        assert r[1] == 0 and l[1] == l[2]
        assert all((l[i]+r[i]-(r[0]*l[i-2] if i%4 >= 2 else l[0]*r[i-2])) % 3 == 0
                   for i in range(2,k+1))
        seen.append(tuple(side))
    assert not any(l+r), c
    for dim in (k,k-1):
        if dim >= 2:
            assert all(len({v[:dim+1] for v in seen}) == n for seen in (left,right)), c

print("n normalized_words hits_verified_by_eq1 first_weight_word", flush=True)
missing = []
for n in range(3,21):
    count, first = screen(n)
    print(n, 2**(n-1), count, first, flush=True)
    if not count:
        missing.append(n)
print("F3 missing:", missing)
```
