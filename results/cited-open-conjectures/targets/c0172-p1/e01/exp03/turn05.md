```python
from collections import Counter, deque
from functools import cache
from itertools import combinations, product

# Independently certify the universal palette U=V=(1,2,3). First find
# a small set of starting rim pairs, then verify it with NO dominance
# pruning, closing under every finite continuation of each path.
pairs = list(product(range(1, 5), repeat=2))
U = V = (1, 2, 3)

def incident(j):
    return {U[j//2], V[((j-1)//2) % 3]}

@cache
def rows(j, first, left, right):
    h = incident(j)
    seen = (h | incident((j-1) % 6) if first else
            {U[0]} if j == 0 else h)
    return tuple(sum(1 << (4*(b-1)+c-1) for c in range(1,5)
                     if (not right or (b != c and not ({b,c} & h)))
                     and (left or right or len(seen | {a,c}) >= 3))
                 for a,b in pairs)

@cache
def move(m, s):
    if not s:
        return 0
    bit = s & -s
    return m[bit.bit_length()-1] | move(m, s ^ bit)

def advance(rel, j, first, left, right):
    m = rows(j, first, left, right)
    return tuple(move(m, s) for s in rel)

def subset(r, s):
    return all((a & b) == a for a,b in zip(r,s))

def closure(wrap, starts, prune):
    prev = {(wrap, tuple(1 << i for i in starts))}
    sizes = []
    for j in range(6):
        bits = (0,) if j == 0 else (0,1)
        reached = [set(),set()]
        q = deque()
        def add(bit, r):
            bucket = reached[bit]
            if r in bucket:
                return
            if prune:
                if any(subset(old,r) for old in bucket):
                    return
                bucket.difference_update([old for old in bucket if subset(r,old)])
            bucket.add(r)
            q.append((bit,r))
        for left,r in prev:
            for b in bits:
                s = advance(r,j,True,left,b)
                if j == 0:  # slit length at least two; all five other lengths >= 1
                    s = advance(s,0,False,0,0)
                add(b,s)
        while q:
            left,r = q.popleft()
            if r in reached[left]:
                for b in bits:
                    add(b,advance(r,j,False,left,b))
        sizes.append(tuple(map(len,reached)))
        prev = {(b,r) for b in bits for r in reached[b]}
    supports = [frozenset(i for i,s in zip(starts,r) if (s >> i) & 1)
                for b,r in prev if b == wrap]
    return supports,sizes

allstarts = tuple(range(16))
frontiers = {}
for wrap in (0,1):
    f,_ = closure(wrap, allstarts, True)
    frontiers[wrap] = f
    print("Final minimal relations, listed by their diagonal supports; wrap",wrap,
          sorted([pairs[i] for i in sorted(s)] for s in f))

def minimum_hitting(sets):
    for k in range(1,17):
        for t in combinations(allstarts,k):
            if all(s.intersection(t) for s in sets):
                return t
    raise AssertionError("A zero diagonal was found")

common = minimum_hitting(frontiers[0]+frontiers[1])
print("Smallest common starting-pair set for both wraps:", [pairs[i] for i in common])
for wrap in (0,1):
    t = minimum_hitting(frontiers[wrap])
    supports,sizes = closure(wrap,t,False)
    assert supports and all(supports)
    print("Wrap:",wrap,"starting pairs:",[pairs[i] for i in t])
    print("Unpruned reachable table counts by (last bit 0, last bit 1):",sizes)
    print("Exact terminal support frequencies (counts of distinct tables):",
          sorted(Counter(tuple(pairs[i] for i in sorted(s)) for s in supports).items()))
```
