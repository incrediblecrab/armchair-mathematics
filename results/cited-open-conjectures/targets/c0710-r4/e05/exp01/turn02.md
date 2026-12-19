```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb, gcd, isqrt
from shutil import which
import json, sys, time

work = Path("/tmp/rudin53_2zs341a6")
sys.path.insert(0, str(work))
from ell import descent, tors_bound, prime_factors, val

print("Local computational tools:", {s: which(s) for s in ("g++","clang++","gp","sage","Magma","magma")})
start = time.monotonic()

@lru_cache(None)
def screen(b,c):
    # The translated, square-rescaled elliptic curve has roots 0,b,c.
    r = (0,b,c)
    try:
        rank, trace = descent(r)
    except AssertionError as e:
        return "incomplete local image", str(e)
    if rank:
        return "positive rank bound", rank
    g, witness = tors_bound(r)
    # A nonidentity rational double of order two must be the LARGEST
    # root over R. It is divisible by 2 over Q iff both root differences
    # there are squares. Thus this test rules out ALL rational 4-torsion.
    no_four = isqrt(c)**2 != c or isqrt(c-b)**2 != c-b
    if g == 4 or ((g & (g-1)) == 0 and no_four):
        return "only branch points", (trace, witness)
    if g == 8:
        # All three differences being squares puts the point in 2E(Q).
        # With full 2-torsion and group order dividing 8, 2E is killed by 2.
        return "only branch points for doubles", (trace, witness)
    return "torsion needs checking", (g, trace, witness)

def symmetric_test(w,i,j):
    # Pair differences w, w-2i, w-2j; all three are positive.
    small, middle, large = (w-2*j)**2, (w-2*i)**2, w*w
    b,c = middle-small, large-small
    common = gcd(b,c)
    scale = 1
    for p in prime_factors(common):
        scale *= p**(2*(val(common,p)//2))
    return screen(b//scale,c//scale)

certified = {"only branch points","only branch points for doubles"}
mirror = []
for i in range(2,26):
    reason, detail = symmetric_test(52,1,i)
    if reason in certified:
        mirror.append(i)
print("Certified forbidden endpoint mirror pairs:", [(i,52-i) for i in mirror])
m = len(mirror)
passing = sum(comb(m,h)*2**h*comb(49-2*m,9-h) for h in range(min(m,9)+1))
print("Mirror rules alone: pass",passing,"of",comb(49,9),"removed",comb(49,9)-passing)

# Recover exclusions for translated/dilated symmetric sextuples directly,
# rather than depending on an unavailable machine-readable rule catalogue.
rules = set()
outcomes = Counter()
for w in range(5,53):
    for i,j in combinations(range(1,(w-1)//2+1),2):
        reason,_ = symmetric_test(w,i,j)
        outcomes[reason] += 1
        if reason in certified:
            for t in range(53-w):
                rules.add(tuple(t+k for k in (0,i,j,w-j,w-i,w)))
print("All symmetric shapes by direct-quotient outcome:",dict(outcomes))
print("Distinct certified symmetric sextuples in 0..52:",len(rules))

# Only import exclusions whose actual indices are specified in the log.
before = len(rules)
for S in [(0,11,14,17,32,47),(11,14,17,32,47,52),(0,1,4,14,17,32),
          (0,2,15,29,42,44),(0,1,8,44,51,52)]:
    norm = tuple(k-min(S) for k in S)
    w = max(norm)
    for shape in (norm,tuple(sorted(w-k for k in norm))):
        for d in range(1,52//w+1):
            for t in range(53-d*w):
                rules.add(tuple(t+d*k for k in shape))
print("Additional explicit-log rule images:",len(rules)-before,"union:",len(rules))
(work/"six.json").write_text(json.dumps(sorted(rules),separators=(",",":")))

E = {0,1,51,52}
reduced = {tuple(sorted(set(S)-E)) for S in rules}
print("Endpoint-reduced sextuples by residual size:",dict(sorted(Counter(map(len,reduced)).items())))
print("Elapsed seconds:",round(time.monotonic()-start,2))
```
