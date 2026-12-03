```python
from itertools import product
from math import comb

# Site i uses coordinates (i, i+1 mod 4).
# The rows of its basis are u=(1,1), v=(1,t).
def experiment(q, ts):
    r = 4
    N, target = r * (2*q - 1), r*q
    w = N + 1  # Every coefficient is <= 2**N, so digit products have no carries.
    mask = (1 << w) - 1
    caps = (q-1, (q-1)//2, (q+1)//2)
    T, loops = {}, {}
    for t in ts:
        M = [[0]*q for _ in range(q)]
        loops[t] = []
        for x, y, h in product(*(range(c+1) for c in caps)):
            a = -(x+y+3*h) % q
            b = (x+t*y+(t+2)*h) % q
            d = x+y+h
            weight = comb(caps[0],x)*comb(caps[1],y)*comb(caps[2],h)
            M[a][b] += weight << (w*d)
            if a == b and d == q:
                loops[t].append((a,x,y,h))
        assert sum(z % ((1 << w)-1) for row in M for z in row) == 1 << (2*q-1)
        T[t] = M

    def multiply(A, B):
        cols = list(zip(*B))
        return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]

    pairs = {(s,t): multiply(T[s],T[t]) for s,t in product(ts, repeat=2)}
    def count(word):
        A, B = pairs[word[:2]], pairs[word[2:]]
        tr = sum(A[a][b]*B[b][a] for a in range(q) for b in range(q))
        return (tr >> (target*w)) & mask

    baseline = (2,)*r
    print("q,N,target,baseline indexed count:", q,N,target,count(baseline))
    print("baseline length-q loops (boundary,x,y,h):", loops[2])
    results = {}
    for word in product(ts, repeat=r):
        rep = min(word[i:]+word[:i] for i in range(r))
        if rep not in results:
            results[rep] = count(rep)
    lo = min(results, key=results.get)
    hi = max(results, key=results.get)
    missing = [rep for rep,n in results.items() if not n]
    print("frame alphabet, words, rotation classes:", ts,len(ts)**r,len(results))
    print("min:", lo,results[lo], "max:", hi,results[hi])
    print("zero-count classes:", len(missing), "first:", missing[:1], flush=True)

experiment(9, (0,2,3,5,6,8))  # all t modulo 9 for which det=t-1 is a unit
experiment(27, (2,))
```
