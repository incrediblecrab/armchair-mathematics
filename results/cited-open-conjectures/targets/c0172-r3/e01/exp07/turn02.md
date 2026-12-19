```python
from itertools import permutations, product
from functools import cache
from collections import deque

# Try to compress the shell certificate: give all guards on a shell
# the same color. Corners are O0,O1,O2,I0,I1,I2 in this order.
faces = [tuple(j for j in range(3) if j != i) + (3+i,) for i in range(3)]
faces += [tuple(3+j for j in range(3) if j != i) + (i,) for i in range(3)]
inc = [sum(1 << f for f,t in enumerate(faces) if v in t) for v in range(6)]
covers = {}
for inner in permutations(range(4), 3):
    col = (0,1,2) + inner
    eligible = sum(1 << f for f,t in enumerate(faces)
                   if len({col[v] for v in t}) == 3)
    base = [{col[w] for w in range(6) if w % 3 != v % 3} for v in range(6)]
    for g in range(4):
        covers[inner,g] = {
            m for m in range(64) if not (m & ~eligible)
            and all(len(b | ({g} if m & inc[v] else set())) >= 3
                    for v,b in enumerate(base))
        }
remaining = set(range(64))
templates = []
while remaining:
    t = max(covers, key=lambda t: len(remaining & covers[t]))
    new = remaining & covers[t]
    if not new:
        break
    templates.append((t, len(new)))
    remaining -= new
print("uniform-guard certificate templates ((inner,guard), newly covered):", templates)
print("shell masks not covered by these templates:", sorted(remaining))

# Wheel W_n: hub color 3, cyclic rim colors from {0,1,2}.
# Face i = (hub,i,i+1); q_i=1 means a self-sufficient patch.
# Pin rim 0,1,2 to colors 0,1,2, so the hub needs no help.
# A marked face must be rainbow. An uncovered rim vertex must
# see different colors on its predecessor and successor.
@cache
def step(p,q,S,pin=None):
    R = 0
    for a,b in product(range(3), repeat=2):
        if S >> (3*a+b) & 1:
            for c in (range(3) if pin is None else (pin,)):
                if q and b == c:
                    continue
                if not (p or q) and a == c:
                    continue
                R |= 1 << (3*b+c)
    return R

# State for prefix q_0,...,q_{n-2}: first bit, last bit, and
# exact set of possible last two rim colors. Every prefix length
# >=2 is reached by this finite closure. Try both closing bits.
prefix = {(first,last,1 << (3*1+2)): (first,last)
          for first,last in product(range(2),repeat=2)}
todo = deque(prefix)
fail = []
while todo:
    state = todo.popleft()
    first,p,S = state
    for q in range(2):
        if not step(q,first,step(p,q,S,0),1):
            fail.append(prefix[state]+(q,))
        nxt = (first,q,step(p,q,S))
        if nxt not in prefix:
            prefix[nxt] = prefix[state]+(q,)
            todo.append(nxt)
print("wheel closure: reachable states, closing checks, failed checks:",
      len(prefix), 2*len(prefix), len(fail))
if fail:
    print("first failed pinned wheel word:", min(fail,key=len))

# Independent direct counts of pinned rim assignments for small necklaces.
for n in range(3,10):
    counts = [0]*(1 << n)
    for tail in product(range(3),repeat=n-3):
        c = (0,1,2)+tail
        rainbow = sum(1 << i for i in range(n) if c[i] != c[(i+1)%n])
        bad = sum(1 << i for i in range(n) if c[i-1] == c[(i+1)%n])
        s = rainbow
        while True:
            touched = s | ((s << 1) & ((1 << n)-1)) | (s >> (n-1))
            if bad & ~touched == 0:
                counts[s] += 1
            if s == 0:
                break
            s = (s-1) & rainbow
    print("rim length, words, min/max pinned witnesses:", n,len(counts),min(counts),max(counts))
```
