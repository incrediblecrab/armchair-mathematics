```python
from itertools import combinations
from collections import Counter

walks = [(a,g,b,f,c,e,d) for a,b,c,d,e,f,g in combinations(range(9),7)]
words = []
for A in combinations(range(9),3):
    for B in combinations([i for i in range(9) if i not in A],3):
        w = tuple(0 if i in A else 1 if i in B else 2 for i in range(9))
        if not any(all(abs(w[a]-w[b]) <= 1 for a,b in zip(p,p[1:])) for p in walks):
            words.append(w)
assert len(words) == 164

def left(w):
    return tuple(x for x in w if x != 2)

def right(w):
    return tuple(x-1 for x in w if x != 0)

def table(i):
    # The window is (i,i+1,i+2) modulo 9. Its projection must
    # end at type 0 whenever the window contains that type.
    anchor = (-i) % 9
    return [w for w in words if anchor >= 3 or w[-1] == anchor]

print("Allowed windows by starting type:", [len(table(i)) for i in range(9)])
for radius in range(1,5):
    # Exact on the type interval [-radius,radius]: two orders agreeing
    # on the shared pair can always be interleaved into one total order.
    dp = Counter(right(w) for w in table(-radius))
    for i in range(-radius+1,radius-1):
        nxt = Counter()
        for w in table(i):
            nxt[right(w)] += dp[left(w)]
        dp = nxt
    print("radius", radius, "compatible window tuples:", sum(dp.values()))

pairs = sorted({left(w) for w in words} | {right(w) for w in words})
closed = 0
for initial in pairs:
    dp = Counter({initial:1})
    for i in range(9):
        nxt = Counter()
        for w in table(i):
            nxt[right(w)] += dp[left(w)]
        dp = nxt
    closed += dp[initial]
print("Compatible cyclic tuples before testing global precedence:", closed)

middle = table(-1)
L = {right(w) for w in table(-2)}
R = {left(w) for w in table(0)}
print("Centered at the last type, (left extendible,right extendible):",
      sorted(Counter((left(w) in L,right(w) in R) for w in middle).items()))
```
