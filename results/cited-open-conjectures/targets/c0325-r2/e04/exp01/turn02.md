```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache

# Canonical one-color profiles from turn 1; retain every carrier labeling.
P = [
    ((1,2,4,8,16), (3,5,10,12,22,25)),
    ((1,2,4,24), (3,9,14,18,21)),
    ((1,2,4,24), (7,9,10,12,17,18,20)),
    ((1,2,28), (5,6,9,10,19)),
    ((1,6,24), (3,9,10,12,18,21)),
    ((3,28), (5,6,9,10,17,18)),
]
bc = int.bit_count

@lru_cache(None)
def boards(idx, transpose):
    vertices = P[idx][1]
    result = []
    for assignment in product(range(5), repeat=len(vertices)):
        if len(set(assignment)) != 5:
            continue
        board = 0
        for s, j in zip(vertices, assignment):
            cells = (sum(1 << (5*i+j) for i in range(5) if s >> i & 1)
                     if transpose else s << (5*j))
            if cells & board:
                break
            board |= cells
        else:
            result.append((assignment, board))
    return result

def flats(a,b,x,y,used):
    d,v = P[a]
    D,V = P[b]
    h = 1024
    F = ([h|s for s in d] + [h|(s<<5) for s in D]
         + [s|(32<<j) for s,j in zip(v,x)]
         + [(s<<5)|(1<<i) for s,i in zip(V,y)]
         + [(1<<i)|(32<<j) for i in range(5) for j in range(5)
            if not used >> (5*j+i) & 1])
    assert all(sum(f & p == p for f in F) == 1
               for i,j in combinations(range(11),2)
               for p in [(1<<i)|(1<<j)])
    return F

subsets = [sum(1<<i for i in L) for n in range(4,12)
           for L in combinations(range(11),n)]

def violation(F):
    for S in subsets:
        sizes = tuple(bc(f&S) for f in F)
        if max(sizes) == bc(S):
            continue
        t = Counter(k for k in sizes if k>=2)
        score = sum((3-k)*n for k,n in t.items())
        if score < 3:
            return S, tuple(sorted(t.items())), score
    return None

names = "ABCDEabcdeH"
def name(s):
    return "".join(names[i] for i in range(11) if s>>i&1)

for a,b in combinations_with_replacement(range(len(P)),2):
    d,v = P[a]
    D,V = P[b]
    ordinary = 25-sum(map(bc,v+V))
    score = ordinary+sum(2-bc(s) for s in d+D+v+V)
    if ordinary<0 or score<3:
        continue
    counts = Counter()
    printed = False
    for x,bx in boards(a,False):
        for y,by in boards(b,True):
            if bx&by:
                continue
            F = flats(a,b,x,y,bx|by)
            w = violation(F)
            if w is None:
                counts["survivor"] += 1
                continue
            S,t,z = w
            counts[(bc(S),t,z)] += 1
            if not printed:
                print("Representative", (a,b), "carriers x,y =", x,y)
                print("  All projective vertices:", " ".join(map(name,sorted(F))))
                print("  Smallest violating restriction:", name(S), "t =",t,
                      "sum (3-k)t_k =",z)
                print("  Restricted vertices:",
                      " ".join(name(f&S) for f in F if bc(f&S)>=2))
                printed = True
    print("Fixed-profile labeled counts", (a,b), "full score", score,
          "total", sum(counts.values()), "by obstruction:", dict(counts))
```
