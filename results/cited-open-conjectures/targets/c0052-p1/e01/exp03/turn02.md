```python
from functools import cache
from math import comb

# Independent check: grow a pair at actual vertices, without Taylor truncation.
# E = one equal-label pair, S = two successive singleton labels.
@cache
def extensions(e, op):
    count = {}
    def add(f, w):
        f = tuple(f)
        count[f] = count.get(f, 0) + w

    for p in range(3):
        if not e[p]:
            continue
        # Both new nodes at one old site: siblings or a two-node chain.
        for q in range(3):
            if q != p:
                f = list(e)
                f[q] += 2
                add(f, e[p])
        # Two distinct old parents, with an ordering only for singletons.
        for q in range(p, 3):
            w = comb(e[p], 2) if q == p else e[p]*e[q]
            if w:
                f = [a+2 for a in e]
                f[p] -= 2
                f[q] -= 2
                add(f, w*(2 if op == "S" else 1))
    return tuple(count.items())

@cache
def abc(e, word):
    if not word:
        return tuple(int(e[1:] == (2*j, 8-2*j)) for j in range(3))
    out = [0, 0, 0]
    for f, w in extensions(e, word[0]):
        for j, v in enumerate(abc(f, word[1:])):
            out[j] += w*v
    return tuple(out)

def separator(v):
    a,b,c = v
    return a, 2*a-2*b+c, 8*b-c-62*a

def words(n):
    return sorted({"E"*r+"S"*(n-r) for r in range(n+1)} |
                  {"S"*(n-r)+"E"*r for r in range(n+1)})

for n in (4,5):
    data = [(word, separator(abc((1,0,0), word))) for word in words(n)]
    print("short length", n, "distinct words", len(data),
          "minima (A,Q(-2),-Q(-8))",
          tuple(min(v[i] for _,v in data) for i in range(3)))

# Check each suffix functional on (x-1)^k y^(2u) z^(2v) by expanding
# the *input* with signs, then computing all six steps without truncating.
basis = [(k,u,v) for k in range(5) for u in range(5-k) for v in range(5-k-u)]
data = []
for word in words(6):
    for k,u,v in basis:
        col = [0,0,0]
        for a in range(k+1):
            w = (-1)**(k-a)*comb(k,a)
            for j,h in enumerate(abc((a,2*u,2*v), word)):
                col[j] += w*h
        h = separator(col)
        if k+u+v:
            data.append((word,(k,u,v),h))
        else:
            assert h == (0,0,0)
mins = tuple(min(h[j] for _,_,h in data) for j in range(3))
print("six-pair suffixes", len(words(6)), "nonconstant columns checked", len(data))
print("minima", mins)
print("attained at", [next((w,b) for w,b,h in data if h[j]==mins[j]) for j in range(3)])
assert mins == (102244,4580128,18507542)
```
