```python
from math import comb
from itertools import product
from functools import cache

@cache
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0, i-d+1):i+1]) for i in range(len(c)+d-1)]
    return tuple(c)

@cache
def growth(n, i):
    v = 0
    for j in range(i, 0, -1):
        if not n:
            break
        k = j
        while comb(k+1, j) <= n:
            k += 1
        n -= comb(k, j)
        v += comb(k+1, j+1)
    return v

def ok(i, a, b):
    if i == 0:
        return a == 1 or b == 0
    return b <= growth(a, i) - int(i >= 3 and a > 0)

def envelopes(ds, prefix, key):
    c = ci(ds)
    top = len(c)-1
    best = {}
    for value in range(c[key]+1):
        states = {0: (0, ())}
        for i, cap in enumerate(c):
            nxt = {}
            domain = (prefix[i],) if i < len(prefix) else range(cap+1)
            for x in domain:
                if i == key and x != value:
                    continue
                choices = [(s+x, p+(x,)) for y,(s,p) in states.items()
                           if i == 0 or (ok(i-1,y,x) and ok(top-i,cap-x,c[i-1]-y))]
                if choices:
                    nxt[x] = max(choices)
            states = nxt
        if states:
            best[value] = max(states.values())
    return best

C = envelopes((4,4,4), (1,3,6,10), 4)
D = envelopes((4,4,4), (1,3,6), 3)
B = envelopes((2,4,4,4), (1,4), 2)
for label, env in [('C',C), ('D',D), ('B',B)]:
    print(label, 'rank -> max length:', {k:v[0] for k,v in env.items()})
for k in range(10,16):
    triples = [(C[c][0]+D[d][0]+B[b][0],c,d,b)
               for c,d,b in product(C,D,B) if c+d+b == k]
    print('hA4',k,'upper bound',max(triples,default=None),
          'triples reaching length 101:', sorted(t for t in triples if t[0]>=101))

omega = sorted((a for a in product(range(5), repeat=5)
                if sum(a)==4 and 4 not in a[1:4]), reverse=True)
w = omega[16]
print('paper tuple, H:', w, sum(x*4**(3-i) for i,x in enumerate(w[:4])))
```
