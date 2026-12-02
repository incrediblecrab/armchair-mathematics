```python
from collections import Counter
from itertools import combinations

e = (1, 2, 3, 4)
x = (2, 1, 4, 3)
u = (-1, 1, 4, 6)
U = (6, 5, 7, -8)
v = (7, 6, 5, -8)  # sole top in the search with q_v(x) = 0
pairs = tuple(combinations(range(4), 2))

def right(p, s):
    a, b, c, d = p
    return ((d-4, b, c, a+4), (b, a, c, d),
            (a, c, b, d), (a, b, d, c))[s]

def length(p):
    return sum(abs((p[j]-p[i])//4) for i, j in pairs)

def reduced(p):
    rev = []
    while p != e:
        s = next(s for s in range(4) if length(right(p, s)) < length(p))
        rev.append(s)
        p = right(p, s)
    return tuple(reversed(rev))

def ideal(p):
    D = {e}
    for s in reduced(p):
        D |= {right(y, s) for y in D}
    return D

def rank_le(p, z):
    for cutoff in range(1, 5):
        a, b = [tuple(w[i] + 4*((cutoff-i-1)//4) for i in range(4))
                for w in (p, z)]
        for q in range(min(a+b), max(a+b)+1):
            if (sum(max(0, (m-q)//4+1) for m in a) >
                sum(max(0, (m-q)//4+1) for m in b)):
                return False
    return True

D = ideal(v)
DU = ideal(U)
A = {p for p in D if rank_le(x, p)}
assert DU <= D and x in ideal(u) and u in DU
lo = min(min(p) for p in D)
hi = max(max(p) for p in D)

def neighbors(p):
    out = set()
    for i, j in pairs:
        for k in range(-((p[j]-lo)//4), (hi-p[j])//4 + 1):
            y = list(p)
            y[i], y[j] = p[j]+4*k, p[i]-4*k
            y = tuple(y)
            if y in D:
                out.add(y)
    return out

N = {p: neighbors(p) for p in D}
assert all(p in N[y] for p in D for y in N[p])
L = length(v)
Y = sorted((y for y in N[x] if y in A and y[0] > y[1] and y[2] > y[3]),
           key=lambda y: (length(y), y))
print("v, reduced word, length:", v, ''.join(map(str, reduced(v))), L)
print("|I_v|, |[x,v]|, degrees on [x,v]:", len(D), len(A),
      sorted(Counter(len(N[p]) for p in A).items()))
print("All upward reflection neighbors of x in M_{1,3} (window,length,degree):",
      [(y, length(y), len(N[y])) for y in Y])
for p in (x, u):
    print("p, d_U, d_v, newly admitted endpoints:",
          p, len(N[p] & DU), len(N[p]), sorted(N[p] - DU))
```
