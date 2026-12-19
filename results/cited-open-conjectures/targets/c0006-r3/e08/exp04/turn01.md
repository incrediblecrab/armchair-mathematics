```python
from itertools import combinations
import numpy as np

runs = np.array([s*i % 11 for s in (1, 3, 5) for i in range(11)])
red = {4, 5, 6, 7}
triangles = sum(all((b-a) % 11 in red for a, b in combinations(triple, 2))
                for triple in combinations(range(11), 3))
print("red residue triangles:", triangles)

def longest(cap):
    x = np.repeat(runs, cap)
    n = len(x)
    L = np.eye(n, dtype=np.int16)
    R = L.copy()
    for gap in range(1, n):
        i = np.arange(n-gap)
        j = i + gap
        d = (x[j]-x[i]) % 11
        blue = (d < 4) | (d > 7)
        L[i,j] = np.maximum(L[i,j-1], np.where(blue, 1+R[i+1,j], 0))
        R[i,j] = np.maximum(R[i+1,j], np.where(blue, 1+L[i,j-1], 0))

    i, j = int(np.argmax(L[:,-1])), n-1
    score = int(L[i,j])
    path = []
    left = True
    while i < j:
        if left:
            if L[i,j] == L[i,j-1]:
                j -= 1
            else:
                path.append(i)
                i += 1
                left = False
        elif R[i,j] == R[i+1,j]:
            i += 1
        else:
            path.append(j)
            j -= 1
            left = True
    path.append(i)
    v = sorted(path)
    assert len(set(v)) == len(v) == score
    assert path == [v[h//2] if h % 2 == 0 else v[-1-h//2]
                    for h in range(score)]
    assert all(int(x[b]-x[a]) % 11 not in red for a,b in zip(path, path[1:]))
    return score, path

for cap in (1, 5, 10, 15, 20, 40):
    score, path = longest(cap)
    if cap == 1:
        print("unit-capacity maximum:", score, "run chain (1-based):",
              [v+1 for v in path])
    else:
        u = cap//5
        print("u, N, P, 66u-P:", u, 33*cap, score, 66*u-score)
        if cap == 5:
            print("u=1 maximizing path: counts in each of the 33 runs:",
                  np.bincount(np.array(path)//cap, minlength=33).tolist())
```
