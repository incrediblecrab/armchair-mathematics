```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

# Test the same augmentation reserve on SIX heavy labels, even when all
# the heavies span more than a 3-flat. For three matched pairs let W be
# the span of their differences. Their six-packet sums fill a coset of
# 3W. If the coset contains zero and dim W=3, it IS 3W. In the 49
# remaining terms, D((C9^5/3W) x C27)=49 forces exactly 27 terms
# summing into 3W. The reserve then completes 45, for every lift.
def pairings(I):
    if not I:
        yield ()
        return
    a = I[0]
    for j in range(1, len(I)):
        for tail in pairings(I[1:j]+I[j+1:]):
            yield ((a, I[j]),)+tail

@lru_cache(None)
def matching_masks(H):
    centered, dependent = defaultdict(int), defaultdict(int)
    powers = [3**i for i in range(H)]
    j = 0
    for six in combinations(range(H), 6):
        for edges in pairings(six):
            bit = 1 << j
            j += 1
            for z in product(range(3), repeat=3):
                # Take z packets from a and 2-z from b at each edge.
                v = sum(t*powers[a]+(2-t)*powers[b]
                        for t,(a,b) in zip(z,edges))
                centered[v] |= bit
                if any(z):
                    v = sum(t*powers[a]+((-t)%3)*powers[b]
                            for t,(a,b) in zip(z,edges))
                    dependent[v] |= bit
    return dict(centered), dict(dependent)

def census(H, h):
    # Normalize an ordered affine basis of h+1 heavy labels. Each of the
    # remaining s labeled points has unique barycentric coordinates
    # summing to one. Repeated projections ARE allowed. Sort matrix rows
    # only by basis symmetry; restore their orbit sizes for exact counts.
    b, s = h+1, H-h-1
    rows = list(product(range(3), repeat=s))
    index = {x:i for i,x in enumerate(rows)}
    centered, dependent = matching_masks(H)
    powers = [3**i for i in range(H)]
    tails = rows[1:]
    tail_codes = [sum(x*p for x,p in zip(z,powers[b:])) for z in tails]
    # Kernel vectors of [I | Y] are precisely (-Yz,z).
    negdot = [[-sum(a*c for a,c in zip(x,z)) % 3 for x in rows]
              for z in tails]
    counts = Counter()
    reps = Counter()
    first_miss = None
    for prefix in combinations_with_replacement(range(len(rows)), b-1):
        last = tuple((1-sum(rows[i][k] for i in prefix))%3 for k in range(s))
        if index[last] < prefix[-1]:
            continue
        I = prefix+(index[last],)
        good = bad = 0
        for tail, dots in zip(tail_codes, negdot):
            v = tail + sum(dots[i]*p for i,p in zip(I,powers))
            good |= centered.get(v, 0)
            bad |= dependent.get(v, 0)
        status = "certified" if good & ~bad else "miss"
        counts[status] += factorial(b)//prod(factorial(n) for n in Counter(I).values())
        reps[status] += 1
        if status == "miss" and first_miss is None:
            first_miss = tuple(tuple(rows[i][k] for i in I) for k in range(s))
    assert sum(counts.values()) == 3**(h*s)
    print("H, rank:", (H,h), "ordered fixed-basis templates:", dict(counts),
          "row-orbits:", dict(reps), "first missed barycentric tails:", first_miss)

for H,h in ((7,4),(7,5),(8,4),(8,5),(9,5)):
    census(H,h)
```
