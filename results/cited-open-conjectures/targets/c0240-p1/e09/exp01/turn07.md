```python
from itertools import combinations
from functools import lru_cache
from math import gcd

# Try to give all nine hard cores the same short certificate format:
# X^j modulo X^5+X^3+X+1, with a multiplier and a few column edits.
Ds = [
    (0,1,2,3,4,5,6,7,10,11), (0,1,2,3,4,5,6,7,10,12),
    (0,1,2,3,4,5,6,8,10,11), (0,1,2,3,4,5,6,8,10,13),
    (0,1,2,3,4,5,7,8,10,12), (0,1,2,3,4,5,7,8,10,13),
    (0,1,2,3,4,5,7,8,12,13), (0,1,2,3,4,5,7,9,10,12),
    (0,1,2,3,4,6,7,9,11,12),
]
base = [1]
for _ in range(14):
    y = base[-1] << 1
    base.append(y ^ (43 if y & 32 else 0))
print("base columns:", base, flush=True)

@lru_cache(maxsize=65536)
def extend(span, x):
    if (span >> x) & 1:
        return 0
    s, result = span, span
    while s:
        b = s & -s
        result |= 1 << ((b.bit_length()-1) ^ x)
        s -= b
    return result

def repair(blocks, edited):
    spans = []
    for b in blocks:
        s = 1
        for j in b:
            if j not in edited:
                s = extend(s, base[j])
                if not s:
                    return None
        spans.append(s)
    incidence = {j: [i for i,b in enumerate(blocks) if j in b] for j in edited}
    def solve(left, spans):
        if not left:
            assert all(s == (1 << 32)-1 for s in spans)
            return ()
        def options(j):
            forbidden = 1 | (1 << base[j])
            for i in incidence[j]:
                forbidden |= spans[i]
            return ((1 << 32)-1) ^ forbidden
        _, j, opts = min((o.bit_count(), j, o)
                         for j in left for o in [options(j)])
        while opts:
            bit = opts & -opts
            opts -= bit
            x = bit.bit_length()-1
            new = spans.copy()
            for i in incidence[j]:
                new[i] = extend(spans[i], x)
            tail = solve(left - {j}, new)
            if tail is not None:
                return ((j, x),) + tail
        return None
    return solve(set(edited), spans)

def certificate(B):
    for k in range(4):
        for u in range(1,15):
            if gcd(15,u) != 1:
                continue
            blocks = [tuple((u*x+t)%15 for x in B) for t in range(15)]
            for edited in combinations(range(15),k):
                changes = repair(blocks,edited)
                if changes is not None:
                    return u, sorted(changes)

checked = 0
for i,D in enumerate(Ds):
    B = sorted(set(range(15)) - set(D))
    cert = certificate(B)
    if cert is None:
        print(i, "no certificate within three edits; placement-mask bound still applies",
              flush=True)
        continue
    u, changes = cert
    cols = base.copy()
    for j,x in changes:
        cols[j] = x
    cols = [cols[(u*j)%15] for j in range(15)]
    words = [sum(1 << j for j,c in enumerate(cols)
                 if (c & a).bit_count() % 2) for a in range(32)]
    assert len(set(words)) == 32 and words[0] == 0
    translates = [sum(1 << ((b+t)%15) for b in B) for t in range(15)]
    hits = sum(bool(w & b) for w in words[1:] for b in translates)
    assert hits == 31*15
    checked += hits
    print(i, "B =", B, "multiplier, edited (position,new column):", cert,
          "distinct words / nonzero-word translate hits:", len(set(words)), hits,
          flush=True)
print("verified nonzero-word/translate incidences:", checked)
```
