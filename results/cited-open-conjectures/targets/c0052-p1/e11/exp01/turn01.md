```python
from collections import Counter
from functools import cache
from itertools import product

@cache
def words(n):
    if n == 0:
        return ((),)
    return tuple((r,) + w for r in (1, 2) if r <= n for w in words(n-r))

# State (p,a,b,c): root-degree parity, then ee, oe, odd EXCLUDING the root.
@cache
def nonroot_step(e, r):
    terms = Counter()
    for j in range(3):
        h = list(e)
        if r == 1 and e[j]:
            h = [v+1 for v in e]
            h[j] -= 2
            terms[tuple(h)] += e[j]
        if r == 2:
            k, l = (j+1) % 3, (j+2) % 3
            # One second-order substitution or two distinct first-order types.
            m = e[k] + e[l] + e[k]*e[l]
            if m:
                h[j] += 2
                terms[tuple(h)] += m
            if e[j] >= 2:
                h = [v+2 for v in e]
                h[j] -= 4
                terms[tuple(h)] += e[j]*(e[j]-1)//2
    return tuple(terms.items())

def split_step(state, r):
    cases = [Counter() for _ in range(r+1)]
    for (p,a,b,c), m in state.items():
        e = (a,b,c)
        for h, v in nonroot_step(e, r):
            cases[0][(p,*h)] += m*v
        if r == 1:
            cases[1][(1-p,a,b+1,c)] += m
        else:
            # One new root child: y D(f) + xz f. Two: y^2 f.
            for (i,j,k), v in nonroot_step(e, 1):
                cases[1][(1-p,i,j+1,k)] += m*v
            cases[1][(1-p,a+1,b,c+1)] += m
            cases[2][(p,a,b+2,c)] += m
    return cases

@cache
def state(w):
    if not w:
        return Counter({(0,0,0,0): 1})
    return sum(split_step(state(w[:-1]), w[-1]), Counter())

def direct(w):
    n = sum(w)
    ties, offset = [], 0
    for r in w:
        if r == 2:
            ties.append(offset)
        offset += r
    out = [Counter() for _ in range(w[-1]+1)]
    # Number each equal-label pair canonically: ancestor first if comparable;
    # otherwise smaller parent index first, breaking a sibling tie left-to-right.
    # Children of each vertex are read in index order.
    for parents in product(*(range(v) for v in range(1,n+1))):
        if any(parents[k] > parents[k+1] for k in ties):
            continue
        deg, level = [0]*(n+1), [0]*(n+1)
        for v, u in enumerate(parents, 1):
            deg[u] += 1
            level[v] = 1-level[u]
        a = sum(deg[v]%2 == 0 and level[v] == 0 for v in range(1,n+1))
        b = sum(deg[v]%2 == 0 and level[v] == 1 for v in range(1,n+1))
        k = parents[-w[-1]:].count(0)
        out[k][(deg[0]%2,a,b,n-a-b)] += 1
    return out

def slices(s):
    out = {}
    for (p,a,b,c), m in s.items():
        i, j = (a+1-p)//2, b//2
        out.setdefault((i,p), Counter())[j] += m
    return out

total_words = total_trees = 0
for n in range(1,9):
    trees = 0
    for w in words(n):
        actual = direct(w)
        predicted = split_step(state(w[:-1]), w[-1])
        assert actual == predicted, (w, actual, predicted)
        trees += sum(sum(case.values()) for case in actual)
    total_words += len(words(n))
    total_trees += trees
    print("N, words, directly enumerated trees:", n, len(words(n)), trees)
print("All case-by-case coefficient comparisons passed:", total_words, total_trees)

w = (2,1,1,2,2)
print("Example word", w, "coefficients in ascending powers; [] means zero")
for k,case in enumerate(split_step(state(w[:-1]),2)):
    ss = slices(case)
    for i in sorted({i for i,p in ss}):
        rows = [ss.get((i,p), {}) for p in (0,1)]
        print("new root children, slice, even/odd:", k, i,
              [[row.get(j,0) for j in range(max(row,default=-1)+1)] for row in rows])
```
