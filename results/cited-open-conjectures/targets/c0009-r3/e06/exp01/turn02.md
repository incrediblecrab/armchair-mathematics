```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

weights = (4, 3, 4, 3, 4, 3, 3)
triples = [tuple((i+j) % 7 for j in range(3)) for i in range(7)]
P = (0, 7, 1, 6, 2, 5, 3, 4)
paths = (P, tuple(7-i for i in P))

def endpoints(w):
    return tuple(x for i, x in enumerate(w) if x not in w[:i] or x not in w[i+1:])

def first_last(w):
    return tuple(dict.fromkeys(w)), tuple(reversed(tuple(dict.fromkeys(reversed(w)))))

def local(s):
    n = sum(s)
    words = []
    for A in combinations(range(n), s[0]):
        for B in combinations(sorted(set(range(n))-set(A)), s[1]):
            w = [2]*n
            for i in A: w[i] = 0
            for i in B: w[i] = 1
            words.append(w)
    W = np.array(words, dtype=np.int8)
    for S in combinations(range(n), 8):
        for p in paths:
            T = W[:, [S[i] for i in p]]
            W = W[~np.all(np.abs(np.diff(T, axis=1)) <= 1, axis=1)]
    good = []
    for row in W.tolist():
        outer = [x for x in row if x != 1]
        if sum(x != y for x,y in zip(outer, outer[1:])) < 3:
            good.append(tuple(row))
    return good

def blue(a,b):
    return (a-b) % 7 in (2,3,4,5)

def blue_safe(w):
    return not any(blue(a,b) and blue(b,c) and blue(c,d) and blue(d,a)
                   for a,b,c,d in combinations(w,4))

def red_safe(w):
    return not any(all(not blue(s[a],s[b]) for a,b in zip(p,p[1:]))
                   for s in combinations(w,8) for p in paths)

types = [tuple(weights[x] for x in t) for t in triples]
tables = {s:local(s) for s in dict.fromkeys(types)}
E = [{endpoints(w) for w in tables[s]} for s in types]
FL = [{first_last(w) for w in e} for e in E]
print("distinct local six-endpoint words by triple:", [len(e) for e in E])

def project(w,t):
    return tuple(t.index(x) for x in w if x in t)

orders = [p for p in permutations(range(7)) if blue_safe(p)]
pr = {p:tuple(project(p,t) for t in triples) for p in orders}
pairs = [(f,l) for f in orders for l in orders
         if all((a,b) in h for a,b,h in zip(pr[f],pr[l],FL))]
assert len(pairs) == 6

# Every full order induces exactly one merge of the seven first and seven
# last occurrences. Delete the other ten vertices, but keep the restrictions
# on the resulting six-endpoint projection in every consecutive class triple.
survivors = []
for f,l in pairs:
    counts = Counter()
    for pos in combinations(range(14),7):
        firstpos = set(pos)
        i = j = 0
        w = []
        for k in range(14):
            if k in firstpos:
                w.append(f[i])
                i += 1
            else:
                x = l[j]
                if x not in f[:i]:
                    break
                w.append(x)
                j += 1
        else:
            w = tuple(w)
            counts["proper"] += 1
            if blue_safe(w):
                counts["blue"] += 1
            else:
                continue
            if not all(project(w,t) in e for t,e in zip(triples,E)):
                continue
            counts["local"] += 1
            if red_safe(w):
                counts["red"] += 1
                survivors.append(w)
    print("first,last:", ''.join(map(str,f)), ''.join(map(str,l)),
          "proper / blue-safe / also local / also red-safe:",
          *(counts[k] for k in ("proper","blue","local","red")), flush=True)
print("surviving endpoint orders:", len(survivors))
print("first three:", survivors[:3])
```
