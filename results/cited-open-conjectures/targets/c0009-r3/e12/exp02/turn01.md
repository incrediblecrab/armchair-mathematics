```python
from itertools import combinations, permutations
from collections import Counter
from math import factorial, prod

D = {1, 4, 7}
def blue(x, y):
    return (x-y) % 8 in D
def tau(x):
    return (4-x) % 8
def word(u, c):
    return u + (2,)*c + tuple(tau(x) for x in reversed(u))
def digits(u):
    return ''.join(map(str, u))

assert not any(blue(x,y) and blue(y,z) and blue(z,x)
               for x,y,z in combinations(range(8), 3))
assert all(blue(x,y) == blue(tau(x),tau(y)) for x in range(8) for y in range(8))

def maxima(w):
    # L[i,j]: starts at i, low first, using positions in [i,j].
    # H[i,j]: starts at j, high first, using positions in [i,j].
    n = len(w)
    L = [[1]*n for _ in w]
    H = [[1]*n for _ in w]
    for i in range(n-2, -1, -1):
        for j in range(i+1, n):
            l, h = L[i][j-1], H[i+1][j]
            if not blue(w[i],w[j]):
                L[i][j] = max(l, 1+h)
                H[i][j] = max(h, 1+l)
            else:
                L[i][j], H[i][j] = l, h
    return max(r[-1] for r in L), max(H[0])

def direct(w):
    best = [1,1]
    for k in range(2,len(w)+1):
        for s in combinations(range(len(w)),k):
            for f in (0,1):
                p = [s[~(t//2)] if (t+f)%2 else s[t//2] for t in range(k)]
                if all(not blue(w[i],w[j]) for i,j in zip(p,p[1:])):
                    best[f] = k
    return tuple(best)

for u in [(0,3,7,2,4,5,6,0,1), (6,2,2,5,7,3,0,4,1,1), (0,0,1)]:
    assert maxima(u) == direct(u)

def degrees(m):
    d = [sum(m[y] for y in range(8) if blue(x,y)) for x in range(8)]
    return sum(k*v for k,v in zip(m,d))//2, max(v for k,v in zip(m,d) if k)

base = (3,0,3,0,3,0,3,0,3)
layouts = set()
raw = 0
for slots in combinations(range(12),3):
    for p in permutations((5,6,7)):
        it, jt = iter(base), iter(p)
        w = tuple(next(jt) if i in slots else next(it) for i in range(12))
        for i,x in enumerate(w):
            if x == 3:
                raw += 1
                layouts.add(w[:i]+w[i+1:])
assert raw == 6600
hist, best = Counter(), None
for u in sorted(layouts):
    w = word(u,5)
    assert degrees([w.count(x) for x in range(8)]) == (138,11)
    l,h = maxima(w)
    assert l == h
    hist[l] += 1
    if best is None or l < best[0]:
        best = l,u
print("fixed slots: raw, unique, low-first maximum histogram:", raw,len(layouts),sorted(hist.items()))
print("fixed best: maximum, U, c, W:",best[0],digits(best[1]),5,digits(word(best[1],5)))

# Size the next search without assuming a particular interpretation of slot widths.
# These weight vectors even allow arbitrary order of the indicated half-word letters.
def compositions(n,k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for t in compositions(n-i,k-1):
                yield (i,)+t

for name,alphabet in [('A',(3,0,5,6,7)),('B',(1,4,7,6))]:
    totals = Counter()
    vectors = Counter()
    for h in range(14):
        c = 27-2*h
        for ns in compositions(h,len(alphabet)):
            m = [0]*8
            m[2] = c
            for x,k in zip(alphabet,ns):
                m[x] += k
                m[tau(x)] += k
            e,d = degrees(m)
            if e >= 136 and d <= 11:
                vectors[c] += 1
                totals[c] += factorial(h)//prod(factorial(k) for k in ns)
    print(name,"weight vectors and unrestricted distinct half-words by c:",
          [(c,vectors[c],totals[c]) for c in sorted(totals)])
```
