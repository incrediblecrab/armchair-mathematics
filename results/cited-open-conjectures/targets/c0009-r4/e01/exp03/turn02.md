```python
from itertools import combinations

def longest(red):
    n = len(red)
    L = [[(i,) for _ in range(n)] for i in range(n)]
    R = [[(j,) for j in range(n)] for _ in range(n)]
    best = (0,)
    for gap in range(1, n):
        for i in range(n-gap):
            j = i + gap
            L[i][j], R[i][j] = L[i][j-1], R[i+1][j]
            if red[i][j]:
                L[i][j] = max(L[i][j], (i,) + R[i+1][j], key=len)
                R[i][j] = max(R[i][j], (j,) + L[i][j-1], key=len)
            best = max(best, L[i][j], R[i][j], key=len)
    return best

def propagate(n):
    # Lift each block cutoff to F(x) = first vertex of the cutoff block
    # (or n). Then F is nondecreasing, F(x)>x, and the blue interval
    # is exactly [F(x), F^3(x)). Maintain a vertexwise upper bound g on F.
    g = [min(n, i+6) for i in range(n)] + [n]
    print("n =", n, flush=True)
    for step in range(n*n):
        h = [g[g[g[i]]] for i in range(n)]
        forced = [[j >= h[i] for j in range(n)] for i in range(n)]
        path = longest(forced)
        print("round", step, "g =", g[:-1], "forced red max =", len(path))
        if len(path) >= 7:
            p = path[:7]
            ranks = tuple(sorted(p).index(x) for x in p)
            assert ranks in ((0,6,1,5,2,4,3), (6,0,5,1,4,2,3))
            assert all(max(x,y) >= h[min(x,y)] for x,y in zip(p,p[1:]))
            print("all cutoffs excluded: forced red P7 =", p, flush=True)
            return
        new = g[:]
        for i in range(n):
            for j in range(i+1, g[i]):
                # F(i)>j forces all of [i,j] to be a short red clique.
                test = [row[:] for row in forced]
                for x,y in combinations(range(i,j+1), 2):
                    test[x][y] = True
                if len(longest(test)) >= 7:
                    new[i] = j
                    break
        for i in reversed(range(n)):
            new[i] = min(new[i], new[i+1])
        if new == g:
            red = [[i < j and (j < g[i] or j >= h[i]) for j in range(n)]
                   for i in range(n)]
            def blue(i,j):
                return g[i] <= j < h[i]
            p7 = [0,0]
            for s in combinations(range(n),7):
                for t,order in enumerate(((0,6,1,5,2,4,3),(6,0,5,1,4,2,3))):
                    p7[t] += all(red[min(s[x],s[y])][max(s[x],s[y])]
                                 for x,y in zip(order,order[1:]))
            c4 = sum(blue(i,j) and blue(j,k) and blue(k,l) and blue(i,l)
                     for i,j,k,l in combinations(range(n),4))
            print("stable envelope: actual longest red path =", longest(red),
                  "direct red P7 counts =", p7, "blue C4 =", c4, flush=True)
            return
        g = new
    raise AssertionError("bounds failed to stabilize")

propagate(21)
propagate(20)
```
