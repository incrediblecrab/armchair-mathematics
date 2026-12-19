```python
from functools import lru_cache
from itertools import combinations_with_replacement, product
from collections import Counter

# Conditional on the successor ordering; do not treat it as proved by the
# bounded-exchange probes. Determine exactly which ordered length lists need
# an unrestricted Hamilton-cycle test.
k, n, T = 6, 30, 56
w = [max(0, 5*x-13) for x in range(12)] + [T]

def side(m, D):
    q, t = divmod(D, m)
    return (m-t)*w[q] + (t*w[q+1] if t else 0)

cut = {}
end = {}
for a in combinations_with_replacement(range(k+1), 5):
    s = sum(a)
    if not 3 <= s <= n-3:
        continue
    Q = sum(x*(k-x) for x in a)
    D = max(0, (s*(n-s)-3*Q)//2)
    cut[s] = min(cut.get(s, 10**9), side(s,D)+side(n-s,D))
    end[s] = min(end.get(s, 10**9), side(s,D))

def compositions(total):
    if not total:
        yield ()
    for h in range(3,total+1):
        for rest in compositions(total-h):
            yield (h,)+rest

survivors = []
for ls in compositions(n):
    if len(ls)<2 or ls>ls[::-1]:
        continue
    if all(cut[sum(ls[:i])]<T for i in range(1,len(ls))):
        print("passed all prefix cuts:",ls,"disjoint end bound:",end[ls[0]]+end[ls[-1]])
        if end[ls[0]]+end[ls[-1]] < T:
            survivors.append(ls)
assert survivors == [(3,27)]

# Reverse all arcs if necessary so the triangle 0->1->2->0 comes first.
# At saturation every one of the 15 compatible slots sends a backward arc.
# Thus outside y with successor color c<3 must send to triangle vertex c+1
# modulo 3. All other existing cross edges point out of the triangle.
def backward(t, successor_color):
    return successor_color < 3 and t == (successor_color+1)%3

def allowed(a,b):
    return a!=b and not (b<3 and a==(b+1)%3)

# Check the actual TWO directed edges for insertion of t after y, on every
# admissible consecutive outside color triple (a,b,c). This is not a test of
# a single factor-arc swap: all three triangle arcs will be discarded.
checked = Counter()
for a,b,c in product(range(5), repeat=3):
    if not (allowed(a,b) and allowed(b,c)) or b>=3:
        continue
    t = (b+1)%3
    assert a!=t and backward(t,b)       # y -> t
    assert b!=t and not backward(t,c)   # t -> successor(y)
    checked[t] += 1
print("admissible local color triples verified per triangle vertex:",dict(sorted(checked.items())))

# Count every indexed cyclic outside word exactly (no rotation quotient).
# For each word there are five choices of a gap ending in each color 0,1,2.
# Those three gaps are distinct, even if consecutive; insert t=b+1 into
# the chosen gap ending in b. Traversal of the 27-cycle now visits all 30
# vertices once. No edge inside the outside part except its cycle is needed.
multiplicity=(5,5,5,6,6)
counts=[]
for first in range(5):
    @lru_cache(None)
    def paths(rem,last):
        if not any(rem):
            return int(allowed(last,first))
        value=0
        for b,q in enumerate(rem):
            if q and allowed(last,b):
                nxt=list(rem); nxt[b]-=1
                value+=paths(tuple(nxt),b)
        return value
    rem=list(multiplicity); rem[first]-=1
    counts.append(paths(tuple(rem),first))
    paths.cache_clear()
print("admissible indexed cyclic words by first color:",counts,"total:",sum(counts))
print("explicit unrestricted Hamilton cycles per word:",5**3,
      "total (indexed word, insertion cycle) certificates:",sum(counts)*5**3)
```
