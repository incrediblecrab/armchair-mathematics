```python
from itertools import product
from functools import lru_cache
from collections import Counter

# Independent verifier: enumerate by filling matchings between two fixed
# cuts, not by walking the frontier; count extensions without SAT.
H = [((-3,0),), ((-2,0),), ((-2,1),), ((-1,1),), ((-1,2),),
     ((-3,0),(-2,1),(-1,2))]
even = ["21", "21", "013", "113", "110", "301130"]
odd = ["100", "300", "301", "02", "02", "130013"]

def boundary(a, b):
    pins = {}
    for t,h,word in ((0,a,even[a]), (1,b,odd[b])):
        track = sorted({-t} | {j for e in H[h] for j in e})
        assert len(track) == len(word)
        pins.update({2*j+t:int(x) for j,x in zip(track,word)})
    return pins
assert ''.join(map(str,dict(sorted(boundary(5,5).items())).values())) == '310310103103'

def tracks(a,b):
    d = [0]*10
    for shift,h in ((0,a),(10,b)):
        for u,v in H[h]:
            i,j = shift+u,shift+v
            for x,s in ((i,j-i),(j,i-j)):
                if 0 <= x < 10:
                    assert d[x] == 0
                    d[x] = 2*s
    def fill():
        if 0 not in d:
            yield tuple(d)
            return
        i = d.index(0)
        for j in (i+2,i+3):
            if j < 10 and d[j] == 0:
                d[i],d[j] = 2*(j-i),2*(i-j)
                yield from fill()
                d[i] = d[j] = 0
    yield from fill()
halves = [(a,b,d) for a,b in product(range(6),repeat=2) for d in tracks(a,b)]
assert len(halves) == 86

spans = (4,-4,6,-6)
def admissible(st,s):
    # st contains the seven previous colours, newest in the low bits.
    h = max(1,s)
    get = lambda age: (st >> (2*(age-1))) & 3
    c = get(h)
    a,b = [get(h-j) for j in (-1,1,s) if j != h]
    if c == a or c == b:
        return 0
    return (15 ^ (1<<a) ^ (1<<c)) if a == b else ((1<<a) | (1<<b))

single = [[admissible(st,s) for st in range(1<<14)] for s in spans]
@lru_cache(None)
def allowed(code):
    mask = [(15 ^ (1<<(st&3))) if code&16 else 15 for st in range(1<<14)]
    for t,m in enumerate(single):
        if code & (1<<t):
            mask = [x&y for x,y in zip(mask,m)]
    return bytes(mask)
digits = [tuple(c for c in range(4) if m&(1<<c)) for m in range(16)]

def count_extensions(a,b,d):
    pin = boundary(*a)
    pin.update((20+j,x) for j,x in boundary(*b).items())
    assert all(j in pin for i,s in enumerate(d) for j in (i-1,i+1,i+s)
               if not 0 <= j < 20)
    # Unused exterior positions have a fixed dummy value and are never tested.
    root = 0
    for j in range(-7,0):
        root = 4*root + pin.get(j,0)
    layer = {root:1}
    code = [16 if j <= 20 else 0 for j in range(26)]
    for i,s in enumerate(d):
        code[i+max(1,s)] |= 1<<spans.index(s)
    for j,cc in enumerate(code):
        mask = (1<<pin[j]) if j in pin else (15 if j<20 else 1)
        rule = allowed(cc)
        new = {}
        for st,n in layer.items():
            dest = (st<<2) & 16383
            for c in digits[rule[st]&mask]:
                k = dest+c
                new[k] = new.get(k,0)+n
        layer = new
    return sum(layer.values())

hist = Counter()
closed = Counter()
for a,c,v in halves:
    for b,e,w in halves:
        d = tuple(s for pair in zip(v,w) for s in pair)
        n = count_extensions((a,b),(c,e),d)
        if n == 0:
            raise AssertionError(((a,b),(c,e),d))
        hist[n] += 1
        if (a,b) == (c,e):
            closed[n] += 1
def stats(h):
    return dict(blocks=sum(h.values()), minimum=min(h), attaining_min=h[min(h)],
                maximum=max(h), attaining_max=h[max(h)],
                total_extensions=sum(k*v for k,v in h.items()))
print("all boundary-pinned blocks:", stats(hist))
print("same-frontier blocks (also directly close at N=20):", stats(closed))
print("track pins (shape, even, odd):", list(zip(H,even,odd)))
```
