```python
from itertools import product, combinations_with_replacement
from fractions import Fraction
from collections import Counter
from math import comb

# A pin records a sign, not an ordered factor: its constant sign is
# absorbed into the orientation. A pair touching a pin reduces to pins.
# Group 0 is Maj7; group 1 consists of the nine padding coordinates.
counts = Counter()
best = {}
neutral = []
for m in range(1, 8):
    for ap, am, bp in product(range(m+1), repeat=3):
        bm = m-ap-am-bp
        if bm < 0:
            continue
        free = [7-ap-am, 9-bp-bm]
        if min(free) < 0:
            continue
        for pair in [None] + (list(combinations_with_replacement(range(2),2)) if m < 7 else []):
            left = free.copy()
            if pair is not None:
                for u in pair:
                    left[u] -= 1
                if min(left) < 0:
                    continue
            for rel in ([1,-1] if pair is not None else [1]):
                for orient in [1,-1]:
                    # On the constrained face the unpinned pair, if present,
                    # is (y, rel*y), and the signed trade has value orient*y.
                    ok = True
                    ez = Fraction(0)
                    ys = (1,-1) if pair is not None else (1,)
                    for y in ys:
                        s = ap-am
                        z = s+bp-bm
                        if pair is not None:
                            s += (pair[0]==0)*y + (pair[1]==0)*rel*y
                            z += (1+rel)*y
                        v = orient*y
                        if v*s <= left[0]:
                            ok = False
                        ez += Fraction(v*z,len(ys))
                    typ = 'pins' if pair is None else 'one pair'
                    counts[typ,'tested'] += 1
                    if ok:
                        counts[typ,'legal'] += 1
                        gain = -Fraction(256,2**(m+int(pair is not None)))*ez
                        desc = ((ap,am,bp,bm),pair,rel,orient)
                        if typ not in best or gain > best[typ][0]:
                            best[typ] = (gain,desc)
                        if gain == 0:
                            neutral.append(desc)
print('64L baseline', 7*comb(6,3))
print('orbit counts (ordered pair endpoint convention; both orientations)', dict(counts))
print('best nonzero moves by type',best)
print('neutral orbits',neutral)
# Without a pin, the odd projection is either zero or twice the pair
# factor and the latter is never a legal nonzero integer move.
```
