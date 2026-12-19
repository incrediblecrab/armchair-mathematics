```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import factorial
import numpy as np

# Lift the tight C5 example to a full, noncommutative table. Choose
# the first unused identity-neighbor target with the required residue.
C = {i: [d % 5 for d in range(i)] for i in range(1, 35)}
for i, start, s in [(14, 0, "0123443210"), (19, 1, "012343401224130"),
                    (24, 2, "00112233444433221100"),
                    (29, 3, "0011223344420133443212100")]:
    C[i][start:start+len(s)] = map(int, s)

G = [(a,b,c) for a in range(1,7) for b in range(7) for c in range(15)]
index = {x:i for i,x in enumerate(G)}
I = (1,0,0)
def mul(g,h):
    a,b,c = g
    A,B,C = h
    return (a*A % 7, (b*A+B) % 7, (c+C) % 15)
def inv(g):
    a,b,c = g
    k = pow(a,-1,7)
    return (k,-b*k % 7,-c % 15)
avail = [iter([g for g in G if g != I and g[2]%5 == c]) for c in range(5)]
A = {(i,0):I for i in range(1,35)}
for j in range(2,35):
    p = I
    for i in range(j-1,0,-1):
        d = j-i
        t = next(avail[(p[2]+C[j][d]) % 5])
        A[j,d] = mul(inv(p),t)
        if i >= 2:
            p = mul(A[i,1],p)
assert all(g[2]%5 == C[i][d] for (i,d),g in A.items())
def state(w):
    g = I
    pos = {x:i for i,x in enumerate(w)}
    for x in range(2,35):
        d = sum(pos[y] > pos[x] for y in range(1,x))
        g = mul(g,A[x,d])
    return g
w = list(range(1,35))
seen = {state(w)}
for i,j in combinations(range(34),2):
    w[i],w[j] = w[j],w[i]
    seen.add(state(w))
    w[i],w[j] = w[j],w[i]
assert len(seen) == 562
pair = next((x,y) for x,y in combinations(sorted(A),2)
            if mul(A[x],A[y]) != mul(A[y],A[x]))
print("identity neighborhood distinct:",len(seen),"noncommuting table indices:",pair)

# Independent backwards insertion DP, now in ALL 630 states. Core
# positions 1..29 contain labels 5..33. The tail is (34,1,2,3,4).
# Removing the largest remaining label specifies its digit exactly;
# q tracks only pinned positions, in their prescribed relative order.
corepins = (10,5,1)
@lru_cache(None)
def source(h):
    return np.array([index[mul(g,inv(h))] for g in G], dtype=np.intp)
@lru_cache(None)
def fiber(m,q):
    H = np.zeros(630,dtype=object)
    if m == 0:
        assert q == ()
        H[index[I]] = 1
        return H
    pins = tuple(v for v in corepins if v <= m)
    assert len(pins) == len(q)
    if m in pins:
        rlist = (q[pins.index(m)],)
    else:
        rlist = (r for r in range(m) if r not in q)
    for r in rlist:
        pred = tuple(x-(x>r) for x in q if x != r)
        H += fiber(m-1,pred)[source(A[m+4,4+m-1-r])]
    return H
hist = fiber(29,(4,8,9))[source(A[34,4])]
assert sum(hist) == factorial(26)
target = factorial(26)//630
agg = [sum(n for n,g in zip(hist,G) if g[2]%5 == c) for c in range(5)]
dev = tuple(n-126*target for n in agg)
assert dev == (5210,8430,0,-8430,-5210)
print("8-pin fiber DP subproblems:",fiber.cache_info().currsize)
print("forced full-state count:",target,"states at target:",sum(n==target for n in hist))
for v in [min(hist),max(hist)]:
    print("extreme: state, exact count, deviation",G[next(i for i,n in enumerate(hist) if n==v)],v,v-target)
print("C5 masses:",agg,"deviations:",dev)

# Independent extremal-content check at the pin budget and one past it.
# Moving a box up in dominance strictly increases total content.
def content(p):
    return sum(k*(k-1)//2-i*k for i,k in enumerate(p))
for k in (8,15,16):
    shape = (34-k,2)+(1,)*k
    print("ordinary pins",k,"Young shape minimum content",content(shape))
```
