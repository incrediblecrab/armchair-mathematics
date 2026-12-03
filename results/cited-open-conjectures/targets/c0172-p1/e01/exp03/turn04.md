```python
from collections import deque
from functools import cache
from itertools import permutations, product
from time import monotonic

# Can one fixed V palette already work for every slit length and guard mask?
# Use the actual guard bits, not the simultaneous stronger requirements.
U = (1, 2, 3)
palettes = list(permutations(range(1, 5), 3))
ID = sum(1 << (17*i) for i in range(16))
ROW = 65535

@cache
def step(v, j, junction, left, right):
    def hubs(p):
        return {U[p//2], v[((p-1)//2) % 3]}
    h = hubs(j)
    seen = (h | hubs((j-1) % 6) if junction
            else {1} if j == 0 else h)
    rows = [0]*16
    for a,b,c in product(range(1,5), repeat=3):
        if right and (b == c or b in h or c in h):
            continue
        if not (left or right) and len(seen | {a,c}) < 3:
            continue
        rows[4*(a-1)+b-1] |= 1 << (4*(b-1)+c-1)
    return tuple(rows)

@cache
def image(rows, mask):
    if not mask:
        return 0
    bit = mask & -mask
    return rows[bit.bit_length()-1] | image(rows, mask ^ bit)

def advance(rel, rows):
    out = 0
    for i in range(0, 256, 16):
        out |= image(rows, (rel >> i) & ROW) << i
    return out

def exact_trace(v, words):
    r = ID
    for j,w in enumerate(words):
        left = int(words[j-1][-1])
        for i,b in enumerate(map(int,w)):
            r = advance(r,step(v,j,i==0,left,b))
            left = b
    return (r & ID).bit_count()

def closure(v, wrap, end_time):
    prev = ({ID: ()}, {}) if not wrap else ({}, {ID: ()})
    sizes = []
    for j in range(6):
        small = ({}, {})
        q = deque()
        def insert(b,r,words):
            bucket = small[b]
            # For universal nonempty trace, a reachable subrelation
            # dominates a superrelation with the same last guard bit.
            if any((old & r) == old for old in bucket):
                return
            for old in [old for old in bucket if (old & r) == r]:
                del bucket[old]
            bucket[r] = words
            q.append((b,r))
        bits = (0,) if j == 0 else (0,1)
        for l in (0,1):
            for r,words in prev[l].items():
                for b in bits:
                    s = advance(r,step(v,j,True,l,b))
                    w = str(b)
                    if j == 0:
                        s = advance(s,step(v,0,False,0,0))
                        w = "00"
                    insert(b,s,words+(w,))
        pops = 0
        while q:
            l,r = q.popleft()
            if r not in small[l]:
                continue
            words = small[l][r]
            pops += 1
            if pops % 200 == 0 and monotonic() > end_time:
                return None, sizes, False
            if j == 5 and l == wrap and not (r & ID):
                assert exact_trace(v,words) == 0
                return words, sizes, True
            for b in bits:
                s = advance(r,step(v,j,False,l,b))
                insert(b,s,words[:-1]+(words[-1]+str(b),))
        sizes.append(tuple(map(len,small)))
        prev = small
    assert all(r & ID for r in prev[wrap])
    return None, sizes, True

start = monotonic()
universal, blocked, unfinished = [], [], []
for v in palettes:
    bounds = []
    for wrap in (0,1):
        words, sizes, complete = closure(v,wrap,min(start+210,monotonic()+12))
        bounds.append(sizes)
        if not complete:
            unfinished.append(v)
            break
        if words is not None:
            traces = [exact_trace(t,words) for t in palettes]
            blocked.append(v)
            if v == (1,2,3):
                print("V=U blocker: guard words, all 24 exact diagonal counts:", words,traces)
            break
    else:
        universal.append(v)
        print("Universal V:",v,"frontier sizes by wrap bit and path:",bounds)
    if monotonic()-start > 210:
        break
print("Universal single palettes:", universal)
print("Single palettes excluded by a reachable zero diagonal:",blocked)
print("Timed out:",unfinished,"not started:",len(palettes)-len(universal)-len(blocked)-len(unfinished))
```
