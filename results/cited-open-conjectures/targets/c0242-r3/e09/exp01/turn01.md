```python
from math import comb
from collections import Counter

n, p = 8277, 4139
H = [0]
b = 1
for k in range(p):
    if k:
        H.append((H[-1] + pow(k, -1, p)) % p)
    assert (-1)**k * b % (p*p) == (1 - 2*p*H[k]) % (p*p)
    b = b * (n-k) // (k+1)
print("Folded M0 coefficient identity verified at", len(H), "indices")

def boundary(word):
    f = {}
    def put(k, v):
        assert k not in f or f[k] == v
        f[k] = v
    for t in range(9):
        put(t, word[t % 4])
        put(8269+t, word[t % 4])
    for t in range(5):
        put(8273+t, word[t % 4])
    for i in range(5):
        for u in range(2):
            put(2069*i+u, word[u])
    return f

def join(f, q):
    r = n-3-2*q
    c = [(-1)**i * comb(r,i) for i in range(r+1)]
    cols = {}
    for a, w in enumerate((1,-2,1)):
        for j in range(r+4):
            cols[a*q+j] = tuple(w*c[j-t] % q if 0 <= j-t <= r else 0
                                 for t in range(4))
    target = tuple(-sum(col[t]*f[k] for k,col in cols.items() if k in f) % q
                   for t in range(4))
    free = sorted(cols.keys() - f.keys())
    mid = len(free)//2
    def sums(keys):
        v = [(0,0,0,0)]
        for k in keys:
            a,b,c,d = cols[k]
            v += [((x+a)%q,(y+b)%q,(z+c)%q,(w+d)%q) for x,y,z,w in v]
        return v
    lookup = {}
    for m, v in enumerate(sums(free[:mid])):
        lookup.setdefault(v, []).append(m)
    for m, v in enumerate(sums(free[mid:])):
        key = tuple((x-y)%q for x,y in zip(target,v))
        for lo in lookup.get(key, ()):
            mask = lo | (m << mid)
            yield f | {k:(mask >> i)&1 for i,k in enumerate(free)}

for word in ((0,0,0,0),(0,0,1,0)):
    models = [boundary(word)]
    for q in (4133,4129,4127):
        models = [g for f in models for g in join(f,q)]
        print("word", word, "prime", q, "partial assignments", len(models),
              "assigned layers", len(models[0]) if models else None, flush=True)
        if not models:
            break
    if models:
        print("occupied-count histogram:", sorted(Counter(sum(f.values()) for f in models).items()))
        for f in models[:12]:
            print("ones on assigned layers:", sorted(k for k in f if f[k]))
```
