```python
from itertools import product

# Exact same-map test for one flip uv -> xy, without guessing the seed's edges.
# For each corner, "outside" gives the colors on neighbors outside {u,v,x,y}.
# One neighbor per present color suffices: the smaller local degree is already
# two, so even one outside neighbor saturates the degree threshold at three.
before = [(1,2,3), (0,2,3), (0,1), (0,1)]
after  = [(2,3), (2,3), (0,1,3), (0,1,2)]
def passes(word, nb, outside):
    mask = outside
    for j in nb:
        mask |= 1 << word[j]
    return mask.bit_count() >= min(3, len(nb) + outside.bit_count())

def safe(word, rim, tips_have_degree_at_least_three):
    for i in range(4):
        if i in rim:  # A canonical guarded lift already satisfies this corner.
            continue
        lo = int(i >= 2 and tips_have_degree_at_least_three)
        for outside in range(lo, 16):
            if passes(word, before[i], outside) and not passes(word, after[i], outside):
                return False
    return True

for high in (False, True):
    for protected in ((), (0,), (0,1)):
        accepted = 0
        for word in product(range(4), repeat=4):
            u,v,x,y = word
            got = safe(word, protected, high)
            removal_safe = (0 in protected or v in (x,y)) and (1 in protected or u in (x,y))
            addition_safe = high or u == v or (x not in (u,v) and y not in (u,v))
            assert got == (removal_safe and addition_safe)
            accepted += got
        print("added ends known degree >=3:", high, "rim-protected removed ends:", protected,
              "universally safe labeled corner words out of 256:", accepted)
print("independently rim-satisfying lifts per fixed exterior BC witness:", 144*144)
```
