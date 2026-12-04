```python
from itertools import product

s, b, N = 5, 26, 60

def screen(a, d, e, h, t):
    # A quartic derivative has density 2/32 if flat, at least 3/32 otherwise.
    # At the base of a tight chart on all 60 coordinates, sensitivity is a.
    required = 3*N - 32*s + int(a < s)

    # A marked pivot with k address coordinates has exterior sensitivity
    # at most (8-k)//2. The corresponding block-sensitivity bounds are 0,1,3.
    beta = (0, 1, 3)
    loss_if_flat_in_pair = min(
        b-k-beta[(2*s-2-k)//2] for k in range(4, 2*s-1)
    )
    Q = s*b + a - 2*N
    assert loss_if_flat_in_pair - 1 > s*b + s - 2*N
    # Thus no minimum-support chart, including a repaired chart, has a flat
    # singleton or a flat pivot in a pair. In a triple containing a flat i,
    # shifting either other bit must incur multiple losses: a unique repair
    # would put i in a pair. Hence flat triple bits <= multiple triple shifts.
    #
    # Choose the original chart maximizing singletons among minimum-support
    # charts. Every unique pair shift loses a singleton (else a increases).
    pair_multiple = max(0, 2*d - (s-1)*a)
    if a == s and 2*d > (s-1)*a:
        # Even a multiple pair shift must lose a singleton here, as otherwise
        # all s old singleton neighbors and the shortened pair are sensitive.
        return required, -1
    if pair_multiple > Q:
        return required, -1
    return required, 4*h + 5*t + min(3*e, Q-pair_multiple)

logged = [(4,10,12,0,0), (4,11,10,1,0), (4,12,8,2,0),
          (4,12,9,0,1), (4,13,6,3,0), (4,13,7,1,1)]
for p in logged:
    print("profile, required flats, upper bound:", p, *screen(*p))

survivors = []
for a, d, h, t in product(range(s+1), range(b+1), range(12), range(9)):
    e = b-a-d-h-t
    if e < 0 or a+2*d+3*e+4*h+5*t != N:
        continue
    need, bound = screen(a,d,e,h,t)
    if need <= bound:
        survivors.append(((a,d,e,h,t),need,bound))
print("survivors without any price hypotheses:", survivors)
```
