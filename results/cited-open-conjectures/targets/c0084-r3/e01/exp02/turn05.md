```python
from itertools import combinations
from functools import cache
from collections import Counter

def window(n, N, p):
    letters = tuple(2*n-1-i if i in N else i for i in range(n))
    return (letters[p],) + tuple(sorted((letters[i] for i in range(n) if i != p), reverse=True))

@cache
def reduction(w):
    # Right descents, in the order that reduces w to the identity.
    v = list(w)
    n = len(v)
    word = []
    while True:
        i = next((i for i in range(n-1) if v[i] > v[i+1]), n-1)
        if i < n-1:
            v[i], v[i+1] = v[i+1], v[i]
        elif v[i] >= n:
            v[i] = 2*n-1-v[i]
        else:
            assert v == list(range(n))
            return tuple(word)
        word.append(i)

def below(v, w):
    # Greedy subword test on full windows, independent of the flag criterion.
    y = list(v)
    n = len(y)
    for i in reduction(w):
        if i == n-1:
            if y[i] >= n:
                y[i] = 2*n-1-y[i]
        elif y[i] > y[i+1]:
            y[i], y[i+1] = y[i+1], y[i]
    return all(a == i for i, a in enumerate(y))

def reflection(n, i, j, s):
    bar = 2*n-1
    r = list(range(2*n))
    r[i], r[j] = (j,i) if s == 1 else (bar-j,bar-i)
    r[bar-i], r[bar-j] = bar-r[i], bar-r[j]
    return tuple(r)

@cache
def refs(n):
    rr = [reflection(n,i,i,-1) for i in range(n)]
    rr += [reflection(n,i,j,s) for i,j in combinations(range(n),2) for s in (1,-1)]
    assert len(set(rr)) == n*n
    return rr

def apply(r, v):
    return tuple(r[a] for a in v)

@cache
def defect(v, w):
    assert below(v, w)
    return sum(below(apply(r,v), w) for r in refs(len(v))) - len(reduction(w))

def delete_unused(v, k):
    n = len(v)
    out = []
    for z in v:
        a = min(z, 2*n-1-z)
        if a == k:
            assert z == k
            continue
        a -= int(a > k)
        out.append(a if z < n else 2*n-3-a)
    return tuple(out)

# Certify nonnegative one-index insertion on the minimal support
# C = N_U union N_F union {|mark_F|}. It has at most seven indices.
# Test every order pattern on C plus one unused index using full degrees.
grand = Counter()
for n in range(4,9):
    I = range(n)
    subsets = [set(s) for l in range(4) for s in combinations(I,l)]
    hist = Counter()
    for top in combinations(I,3):
        for j in top[1:]:
            w = window(n, top, j)
            for N in subsets:
                for p in I:
                    unused = set(I) - (set(top) | N | {p})
                    if len(unused) != 1:
                        continue
                    x = window(n,N,p)
                    if not below(x,w):
                        continue
                    k, = unused
                    delta = defect(x,w) - defect(delete_unused(x,k),delete_unused(w,k))
                    hist[delta] += 1
    print("rank", n, "core insertion defect deltas", sorted(hist.items()), flush=True)
    grand.update(hist)
print("all core insertions", sum(grand.values()), sorted(grand.items()), flush=True)
assert min(grand) >= 0

n = 6
x = window(n,{4,5},2)
w = window(n,{2,3,4},3)
hidden = apply(reflection(n,3,3,-1), x)
visible = apply(reflection(n,2,3,1), x)
assert below(x,hidden) and below(x,visible)
def signed(v):
    return tuple(z+1 if z<n else z-2*n for z in v)
print("seed: length(w)", len(reduction(w)), "w", signed(w))
for v in (x,hidden,visible):
    print("window", signed(v), "length", len(reduction(v)),
          "degree", defect(v,w)+len(reduction(w)), "defect", defect(v,w))
```
