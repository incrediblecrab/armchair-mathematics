```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial
import numpy as np

def cycles(g):
    seen = set()
    parts = []
    for i in range(len(g)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = g[j], k+1
            parts.append(k)
    return tuple(sorted(parts))

def census(n):
    rows, types = [], []
    for g in permutations(range(n)):
        t = cycles(g)
        if (n-len(t)) % 2 == 0:
            rows.append(g)
            types.append(t)
    P = np.array(rows, dtype=np.int32)
    order = len(rows)
    w = n**np.arange(n, dtype=np.int32)
    lookup = np.full(n**n, -1, dtype=np.int16)
    ids = np.arange(order, dtype=np.int16)
    lookup[P @ w] = ids
    mul = np.array([lookup[g[P] @ w] for g in P], dtype=np.int16)
    inv = lookup[np.argsort(P, axis=1) @ w]
    assert np.all(mul[ids,inv] == 0)

    cid = np.full(order, -1, dtype=np.int16)
    classes = []
    for i in range(order):
        if cid[i] < 0:
            C = np.unique(mul[mul[inv,i],ids])
            assert np.all(cid[C] == -1)
            cid[C] = len(classes)
            classes.append((types[i],len(C)))
    assert sum(k for t,k in classes) == order

    # Every eligible H contains this cyclic subgroup up to S_n conjugation:
    # Cauchy gives an n-cycle for n=5,7 and an order-3 element for n=6.
    # In the last case Jordan excludes a single 3-cycle.
    anchor = types.index((3,3) if n == 6 else (n,))
    K = [0]
    h = anchor
    while h:
        K.append(h)
        h = int(mul[h,anchor])
    K = tuple(sorted(K))
    forbidden = np.array([n >= 6 and t.count(3) == 1
                          and all(j == 3 or j % 3 for j in t) for t in types])
    # A proper H has index >= n: A_n embeds in the symmetric group
    # on its cosets by simplicity, and (n-1)! < |A_n|.
    cap = order//n
    groups = {K}
    todo = [(K,(anchor,))]
    primitive = []
    while todo:
        H, gens = todo.pop()
        hs = np.array(H,dtype=np.int16)
        trans = len(np.unique(P[hs,0])) == n
        def is_block(B):
            return all(not (image & B) or image == B for image in
                       (frozenset(rows[h][j] for j in B) for h in H))
        if trans and not any(is_block(frozenset((0,)+tail))
                             for d in range(2,n//2+1) if n%d == 0
                             for tail in combinations(range(1,n), d-1)):
            primitive.append(frozenset(H))
        tried = np.zeros(order,dtype=bool)
        tried[hs] = True
        for g in range(1,order):
            if tried[g]:
                continue
            # Every member of HgH generates the same overgroup with H.
            tried[mul[np.ix_(mul[hs,g],hs)]] = True
            if forbidden[g]:
                continue
            gen = np.array(gens+(g,),dtype=np.int16)
            seen = np.zeros(order,dtype=bool)
            seen[hs] = True
            front, count = hs, len(H)
            while True:
                out = np.unique(mul[np.ix_(front,gen)])
                front = out[~seen[out]]
                if not len(front):
                    J = tuple(np.flatnonzero(seen).tolist())
                    if J not in groups:
                        groups.add(J)
                        todo.append((J,gens+(g,)))
                    break
                count += len(front)
                if count > cap or np.any(forbidden[front]):
                    break
                seen[front] = True

    maximal = [H for H in primitive if not any(H < J for J in primitive)]
    summaries = Counter()
    for H in maximal:
        hit = {cid[h] for h in H}
        missing = tuple(sorted(c for i,c in enumerate(classes) if i not in hit))
        der = sum(k for t,k in missing)
        summaries[(len(H),order//len(H),missing,der,F(der,order))] += 1
    print("n =", n, "; anchored groups =", len(groups),
          "; primitive by order =", sorted(Counter(map(len,primitive)).items()))
    for (size,index,missing,der,delta), copies in summaries.items():
        print("  maximal anchored copies, |H|, index, missing (type,size), |D|, delta:",
              copies,size,index,missing,der,delta)

for n in (5,6,7):
    census(n)

# Tail arithmetic for x=sqrt(n), y=(n-2)/2, n>=10^6.
# Rosser-Schoenfeld's reciprocal-prime bounds (both valid for t>=286)
# give |S-log(log(y)/log(x))| < 1/log(x)^2 < 1/36.
assert 3**10 < 10**6  # y >= n/3 >= n^(9/10)
assert 3**6 < 1000 < F(27,10)**7
assert sum(F(1,factorial(i)) for i in range(6)) > F(27,10)
# log(9/5) > 2*((9/5)-1)/((9/5)+1) = 4/7; log(2) < 3/4 by convexity.
slo, shi = F(4,7)-F(1,36), F(3,4)+F(1,36)
assert F(1,2) < slo < shi < 1
# With m=floor(x)>=1000, collision <= 2 H_m / m
# <= 2(1+log m)/m <= 2(1+log 1000)/1000 < 16/1000.
tail = F(1,2)-F(1,8)-F(16,1000)
print("Tail S bracket, uniform lower bound, margin above target:",
      slo,shi,tail,tail-F(89,325))
```
