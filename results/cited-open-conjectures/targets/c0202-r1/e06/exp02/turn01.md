```python
from itertools import combinations, groupby
from collections import Counter
from math import comb

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for k in (1, 2, 4, 8, 16, 32):
        x ^= x >> k
    return x

def literal_rank(w):
    t = p = 0
    for ch in w:
        p ^= int(ch)
        t = 2*t + p
    return t

def search(n):
    m = (n-3)//2
    mask = (1 << n)-1
    def rot(x, s):
        return ((x << s) & mask) | (x >> (n-s))
    def ranks(x):
        return [rank(rot(x, s)) for s in range(n)]
    def lowering(t):
        x = gray(t)
        for s in range(1, n):
            if rank(rot(x, s)) < t:
                return s
        return 0
    def period(x):
        return next(s for s in range(1, n+1) if rot(x, s) == x)

    counts = Counter()
    gaps, offsets = Counter(), Counter()
    unique = {}
    example = best = certificate = None
    for cuts in combinations(range(1, m), 4):
        bounds = (0,) + cuts + (m,)
        for start in (0, 1):
            u = ''.join(str(start ^ (j % 2)) * (bounds[j+1]-bounds[j])
                        for j in range(5))
            for c in '01':
                counts['templates'] += 1
                p = u + c + u[::-1]
                x, y = int('01'+p, 2), int('10'+p, 2)
                rx, ry = ranks(x), ranks(y)
                ax, ay = min(rx), min(ry)
                if ax == ay:
                    continue
                counts['distinct_necklaces'] += 1
                common = [s for s in range(n) if rx[s] == ax and ry[s] == ay]
                if not common:
                    continue
                counts['common_shift'] += 1
                shifts = [s for s in common if s != 1]
                if not shifts:
                    continue
                counts['nonwrapping'] += 1
                a, b = sorted((ax, ay))
                d = b-a
                assert (a ^ b) == d and d & (d-1) == 0
                if not 8 <= d <= 512:
                    continue
                counts['gap_in_range'] += 1
                if period(gray(a)) != n:
                    continue
                counts['retained'] += 1
                s, = shifts
                assert gray(a).bit_count() == gray(b).bit_count()
                gaps[d] += 1

                # Exactly one of the two common displayed cube neighbors lies inside.
                diff = gray(a) ^ gray(b)
                assert diff.bit_count() == 2
                bit = diff & -diff
                bridge, = (t for flip in (bit, diff ^ bit)
                           if a < (t := rank(gray(a) ^ flip)) < b)
                bs = lowering(bridge)
                counts['bridge_lowered'] += bool(bs)

                witnesses = []
                first = None
                for t in range(a+1, b):
                    k = lowering(t)
                    if not k:
                        first = t
                        break
                    witnesses.append(k)
                counts['interior_ranks_tested'] += len(witnesses) + (first is not None)
                record = (bridge, bool(bs), first)
                assert unique.setdefault((a, b), record) == record
                desc = dict(n=n, U=u, c=c, lower_prefix='01' if ax < ay else '10',
                            left_shift=s, a=a, b=b, bridge=bridge)
                if first is not None:
                    offsets[first-a] += 1
                    counts['first_is_bridge'] += first == bridge
                    score = (bool(bs), first-a, d)
                    if best is None or score > best:
                        best = score
                        fr = ranks(gray(first))
                        assert fr[0] == min(fr) == first
                        example = dict(**desc, bridge_lowering_shift=bs,
                                       bridge_rotated_rank=rank(rot(gray(bridge), bs)),
                                       first_interior_minimum=first,
                                       min_rank_over_its_nonidentity_rotations=min(fr[1:]))
                    continue

                counts['hits'] += 1
                if certificate is None:
                    # Independent MSB-first, string-based replay of the whole gap.
                    def word(t):
                        return format(gray(t), f'0{n}b')
                    def rr(t, k):
                        w = word(t)
                        return literal_rank(w[k:]+w[:k])
                    end_checks = [[rr(t,k) for k in range(n)] for t in (a,b)]
                    assert [min(z) for z in end_checks] == [a,b]
                    assert all(rr(a+i,k) < a+i for i,k in enumerate(witnesses, 1))
                    assert all(word(a)[k:]+word(a)[:k] != word(a) for k in range(1,n))
                    certificate = dict(**desc, endpoints=(word(a),word(b)),
                                       endpoint_rotation_ranks=end_checks,
                                       least_period=n,
                                       weights=(word(a).count('1'),word(b).count('1')),
                                       interior_lowering_shifts_RLE=[
                                           (k,sum(1 for _ in run))
                                           for k,run in groupby(witnesses)])

    assert counts['templates'] == 4*comb(m-1,4)
    print('n =', n, dict(counts), flush=True)
    print('unique retained / bridge lowered / hits:', len(unique),
          sum(v[1] for v in unique.values()), sum(v[2] is None for v in unique.values()))
    print('retained gap sizes:', sorted(gaps.items()),
          'first interior minimum offsets:', sorted(offsets.items()))
    print('obstructed example:', example, flush=True)
    if certificate is not None:
        print('COUNTEREXAMPLE:', certificate, flush=True)

for n in (39,45,51):
    search(n)
```
