```python
from fractions import Fraction
from collections import Counter

# A partition p of n-2 lists the positive entries of degree minus one.
def partitions(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for tail in partitions(s - a, a):
            yield (a,) + tail

def greedy_parents(p):
    par = [-1]
    for i, a in enumerate(p):
        assert i < len(par)
        par.extend([i] * (a + (i == 0)))
    assert len(par) == sum(p) + 2
    return par

# Exact product by the ordinary shortest-path distance matrix.
# Across edge parent[i] -> i, distances decrease by one on i's
# subtree and increase by one on its complement.
def multiply(par, x):
    s = x.copy()
    for i in range(len(s) - 1, 0, -1):
        s[par[i]] += s[i]
    y = [sum(s[1:])]
    for i in range(1, len(s)):
        y.append(y[par[i]] + s[0] - 2*s[i])
    return y

def ratios(p, k):
    par = greedy_parents(p)
    x = [1] * len(par)
    for _ in range(k):
        x = multiply(par, x)
    return x, multiply(par, x)

S = 10**9
def bounds(p, k):
    x, y = ratios(p, k)
    return (min(S*b//a for a, b in zip(x, y)),
            max((S*b+a-1)//a for a, b in zip(x, y)))

def transfers(p):
    # Move one unit from a positive donor to an at-least-as-large
    # recipient. Equal parts denote distinct vertices.
    for i, a in enumerate(p):
        if i and p[i-1] == a:
            continue
        for j in range(i+1, len(p)):
            if j > i+1 and p[j] == p[j-1]:
                continue
            q = list(p)
            q[i] += 1
            q[j] -= 1
            yield tuple(sorted(filter(None, q), reverse=True))

def complete(n, delta):
    q, r = divmod(n-2, delta-1)
    return (delta-1,)*q + ((r,) if r else ())

stats = Counter()
direct = Counter()
closest = {}
reversals = {}
ambiguous = []
seq_count = 0

for n in range(4, 33):
    B = {p: bounds(p, 24) for p in partitions(n-2, n-2)}
    seq_count += len(B)
    refined = {}
    def difference(p, q):
        # Returns outward bounds on S*(rho(p)-rho(q)).
        l, u = B[p][0] - B[q][1], B[p][1] - B[q][0]
        if l <= 0 <= u:
            for t in (p, q):
                if t not in refined:
                    refined[t] = bounds(t, 64)
            l, u = refined[p][0]-refined[q][1], refined[p][1]-refined[q][0]
        return l, u

    for p in B:
        delta = p[0]+1
        c = complete(n, delta)
        if p != c:
            l, u = difference(p, c)
            direct["complete smaller" if l > 0 else
                   "rival smaller" if u < 0 else "unresolved"] += 1
            if u < 0 and "conjecture" not in reversals:
                reversals["conjecture"] = (n, p, c, l, u)
        seen = set()
        for q in transfers(p):
            assert q in B and q != p and q not in seen
            seen.add(q)
            cat = ("changed maximum" if q[0] != p[0] else
                   "fixed maximum, beyond paper range" if n > delta**2+1 else
                   "fixed maximum, in known range")
            l, u = difference(p, q)
            verdict = "decrease" if l > 0 else "reversal" if u < 0 else "unresolved"
            stats[cat, verdict] += 1
            if l > 0 and (cat not in closest or u < closest[cat][-1]):
                closest[cat] = (n, p, q, l, u)
            if u < 0 and cat not in reversals:
                reversals[cat] = (n, p, q, l, u)
            if l <= 0 <= u and len(ambiguous) < 3:
                ambiguous.append((n, p, q, l, u))

print("orders 4..32; greedy degree sequences:", seq_count)
print("exact transfer counts:", sorted(stats.items()))
print("direct fixed-maximum complete-tree comparisons:", sorted(direct.items()))
print("gap endpoints below are integers divided by", S)
print("smallest certified upper gap by class:", closest)
print("reversals:", reversals, "unresolved examples:", ambiguous)

# Find a short exact, independently reproducible separator for each witness.
for label, (n, p, q, l, u) in {**closest, **reversals}.items():
    small, large = (q, p) if l > 0 else (p, q)
    for k in range(65):
        xs, ys = ratios(small, k)
        xl, yl = ratios(large, k)
        upper = max(Fraction(b, a) for a, b in zip(xs, ys))
        lower = min(Fraction(b, a) for a, b in zip(xl, yl))
        if upper < lower:
            print("separator:", label, "n =", n, "small =", small,
                  "large =", large, "k =", k, "upper =", upper, "lower =", lower)
            break
```
