```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations

# A normalized boundary of grade t=nu[0] is encoded by the three arms
# lambda, mu, and (t-nu[5],...,t-nu[0]). Encode an arm by its t column
# heights, including zero columns. The two input determinant atoms are separate.
@cache
def rows(a):
    return tuple(sum(h >= i for h in a) for i in range(1, 7))

def tableaux(L, U, N, limit=None):
    if sum(L) + sum(U) != sum(N) or any(x > z for x, z in zip(L, N)):
        return 0
    cells = [(r, j) for r in range(6) for j in range(N[r]-1, L[r]-1, -1)]
    grid = [[0] * n for n in N]
    used = [0] * 6
    def visit(k):
        if k == len(cells):
            return 1
        r, j = cells[k]
        lo = grid[r-1][j] + 1 if r and j >= L[r-1] else 1
        hi = min(r+1, grid[r][j+1] if j+1 < N[r] else 6)
        total = 0
        for v in range(lo-1, hi):
            if used[v] >= U[v] or (v and used[v] >= used[v-1]):
                continue
            used[v] += 1
            grid[r][j] = v+1
            total += visit(k+1)
            used[v] -= 1
            if limit is not None and total >= limit:
                return limit
        return total
    return visit(0)

@cache
def coefficient(arms):
    a, b, d = arms
    t = len(d)
    return tableaux(rows(a), rows(b), tuple(t-x for x in rows(d)[::-1]))

@cache
def splits(a, s):
    out = set()
    for I in combinations(range(len(a)), s):
        I = frozenset(I)
        out.add((tuple(x for i,x in enumerate(a) if i in I),
                 tuple(x for i,x in enumerate(a) if i not in I)))
    return tuple(out)

def decomposable(arms):
    a, b, d = arms
    for s in range(1, len(a)//2+1):
        choices = defaultdict(list)
        for e, f in splits(d, s):
            choices[sum(e)].append((e, f))
        for g, h in splits(a, s):
            for i, j in splits(b, s):
                for e, f in choices.get(6*s-sum(g)-sum(i), ()):
                    if (coefficient(tuple(sorted((g,i,e)))) and
                        coefficient(tuple(sorted((h,j,f))))):
                        return True
    return False

# Use the reported necessary real-root condition only as a candidate filter.
# Every retained object is checked directly for positivity and for ALL
# two-summand decompositions, not only decompositions into known real roots.
total = 2
for t in range(1, 9):
    arms = list(combinations_with_replacement(range(6), t))
    size = [sum(a) for a in arms]
    sq = [sum(v*v for v in Counter(a).values()) for a in arms]
    by_type = defaultdict(list)
    for k in range(len(arms)):
        by_type[size[k], sq[k]].append(k)
    reps = []
    for i, a in enumerate(arms):
        for j in range(i, len(arms)):
            for k in by_type.get((6*t-size[i]-size[j], t*t+2-sq[i]-sq[j]), ()):
                if k < j:
                    continue
                x = (a, arms[j], arms[k])
                if coefficient(x) and not decomposable(x):
                    assert coefficient(x) == 1
                    reps.append(x)
                    total += len(set(permutations(x)))
    print("grade", t, "cumulative oriented atoms including determinants", total)
    print(" ".join("/".join("".join(map(str,a)) for a in x) for x in reps), flush=True)
    if total >= 114:
        assert total == 114
        break
```
