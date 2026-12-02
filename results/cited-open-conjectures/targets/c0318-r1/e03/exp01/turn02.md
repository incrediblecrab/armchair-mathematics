```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb

def test_fan_row(n):
    chords = [(a, b) for a, b in combinations(range(n), 2) if 1 < b-a < n-1]
    bit = {c: 1 << j for j, c in enumerate(chords)}
    def edge(a, b):
        return bit.get(tuple(sorted((a, b))), 0)

    @cache
    def triang(a, b):
        if b-a <= 2:
            return (0,)
        return tuple(edge(a,k) | edge(k,b) | l | r
                     for k in range(a+1,b)
                     for l in triang(a,k) for r in triang(k,b))

    T = triang(0,n-1)
    assert len(T) == len(set(T)) == comb(2*n-4,n-2)//(n-1)
    fans = {sum(edge(v,j) for j in range(n)) for v in range(n)}
    assert len(fans) == n and fans <= set(T)
    ears = [edge((j-1)%n,(j+1)%n) for j in range(n)]
    def tips(t):
        return sum(1 << j for j,e in enumerate(ears) if t & e)

    # Exhaust only columns that could have a nonzero fan-orbit entry.
    # Rotation suffices to put a specified fan at vertex 0.
    F = sum(edge(0,j) for j in range(n))
    D = [t for t in T if not t & F]
    assert set(D) == {t for t in T if t & ears[0]}
    assert len(D) == comb(2*n-6,n-3)//(n-2)
    assert tips(F) == (1 << 1) | (1 << (n-1))
    # All possible second members share ears[0], so no third member exists.
    full = (1 << n)-1
    counts = Counter((tips(F) | tips(t)).bit_count() for t in D)
    assert all(tips(F) | tips(t) != full for t in D)
    assert tips(F) != full
    print(f"n={n}: |T|={len(T)}, fan={F:#x}, orbit size={len(fans)}, "
          f"common mate chord={(1,n-1)}, mates={len(D)}, "
          f"fan-pairs by number of covered tips={dict(sorted(counts.items()))}, "
          f"ear-complete cliques containing a fan=0, separator dot RHS={-len(fans)}")

for n in (9,10,11):
    test_fan_row(n)
```
