```python
from itertools import combinations, product
from collections import Counter
from functools import cache
from math import factorial, prod

# One side: the 13 light arcs from A into A+z (or their reversals on B).
# Keys are sorted ordinary heavy demands and distinguished root demand.
def signature(d):
    return tuple(sorted(d[:5])), d[5]

light = Counter()
choices = [list(combinations([j for j in range(6) if j != i], 2 if i < 2 else 3))
           for i in range(5)]
for rows in product(*choices):
    d = [4]*5 + [3]
    for row in rows:
        for j in row:
            d[j] -= 1
    if min(d) >= 0:
        light[signature(d)] += 1
assert all(sum(s)+z == 10 for s,z in light)

# Count simple heavy matrices with the specified margins and forbidden z->z.
@cache
def unrestricted(r, c):
    if not r:
        return int(not any(c))
    ans = 0
    for J in combinations([j for j,v in enumerate(c) if v], r[0]):
        a = list(c)
        for j in J:
            a[j] -= 1
        ans += unrestricted(r[1:], tuple(sorted(a, reverse=True)))
    return ans

@cache
def matrices(left, right):
    r, x = left
    c, y = right
    ans = 0
    for J in combinations([j for j,v in enumerate(c) if v], x):
        a = list(c) + [y]
        for j in J:
            a[j] -= 1
        ans += unrestricted(r[::-1], tuple(sorted(a, reverse=True)))
    return ans

allbases = sum(v*w*matrices(l,r) for l,v in light.items() for r,w in light.items())

# The two-root forest polynomial is the principal Laplacian minor of K_{6,6}
# at z+,z-. After factoring out every ordinary variable once, its two terms
# are X^5 Y^5 and -X^4 Y^4 (X-x_z)(Y-y_z), with X,Y the side sums.
def multinomial(d):
    return 0 if min(d)<0 else factorial(sum(d))//prod(factorial(i) for i in d)

P = Q = 0
for (s,z), w in light.items():
    d = [i-1 for i in s] + [z]
    if min(d) < 0:
        continue
    P += w*multinomial(d)
    for i in range(5):
        d[i] -= 1
        Q += w*multinomial(d)
        d[i] += 1
forestbases = P*P-Q*Q

# Independent enumeration by unlabelled rooted trees. Colours alternate
# from the fixed root. Its degree is <=3; other vertices have <=3 children.
from itertools import combinations_with_replacement
trees = {1:[()]}
sizes = {():1}
for n in range(2,12):
    result = []
    def build(rem, lo, children):
        if not rem:
            result.append(tuple(children))
            return
        if len(children)==3:
            return
        for sz in range(lo,rem+1):
            for t in trees.get(sz, ()):
                if children and sz==lo and t<children[-1]:
                    continue
                build(rem-sz, sz, children+[t])
    build(n-1,1,[])
    trees[n] = result
    sizes.update((t,n) for t in result)

@cache
def aut(t):
    return prod(aut(k) for k in t)*prod(factorial(v) for v in Counter(t).values())

def degrees(t, side):
    d = [[],[]]
    def walk(children, level):
        for sub in children:
            d[level].append(1+len(sub))
            walk(sub,1-level)
    walk(t,1-side)
    return d

def permcount(s):
    return factorial(len(s))//prod(factorial(v) for v in Counter(s).values())

sizecounts = Counter()
types = Counter()
for n in range(1,12):
    for t in trees[n]:
        d = degrees(t,0)
        for u in trees[12-n]:
            e = degrees(u,1)
            if len(d[0])+len(e[0]) != 5:
                continue
            s = tuple(sorted(d[0]+e[0]))
            r = tuple(sorted(d[1]+e[1]))
            numerator = factorial(5)**2 * light[s,len(t)] * light[r,len(u)]
            denominator = aut(t)*aut(u)*permcount(s)*permcount(r)
            weight, rem = divmod(numerator,denominator)
            assert not rem
            if weight:
                sizecounts[n-1] += weight
                types[n-1] += 1
assert sum(sizecounts.values()) == forestbases

# In the underlying ordinary graph each side is weakly connected:
# a disconnected side would split 2+3 (no singleton has enough targets).
# The pair needs both marked vertices and both root contacts, and all
# three unmarked vertices then also need the root, exceeding capacity 3.
# The prescribed matching joins the sides. Thus switching rank = 10-1.
print("light completions, margin signatures:", sum(light.values()),len(light))
print("all labelled degree-compatible bases:",allbases)
print("minor factors P,Q:",P,Q)
print("two-tree bases, normalized signings per base, total:",forestbases,2**23,forestbases*2**23)
print("by ordinary vertices in z+ tree (size, forest types, completed bases):")
print(sorted((i,types[i],sizecounts[i]) for i in sizecounts))
print("tree-excess bound survivors (each component excess 2*i+3 <= 17):",
      sum(types[i] for i in range(3,8)),sum(sizecounts[i] for i in range(3,8)))
```
