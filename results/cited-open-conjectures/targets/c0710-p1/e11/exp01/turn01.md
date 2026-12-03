```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from pathlib import Path
from math import gcd
from sympy import primerange
import json, tempfile

work = Path(tempfile.mkdtemp(prefix="rudin_forced59_", dir="."))
print("work:", work)
print("existing mask inputs:", [str(f) for pat in ("*mask*.json","*mask*.txt","*mask*.csv") for f in Path(".").glob(pat) if f.is_file()])

P = list(primerange(59,998))
def bits(S):
    return sum(1 << i for i in S)
def indices(b):
    return tuple(i for i in range(b.bit_length()) if b >> i & 1)

# Entry i has bit t set exactly when t+i has character 0 or the chosen sign.
admiss = {}
for p in P:
    full = (1 << p)-1
    sq = bits({u*u % p for u in range(p)})
    signs = (sq, (full ^ sq) | 1)
    admiss[p] = [[((b | (b << p)) >> i) & full for i in range(57)] for b in signs]
def witnesses(S,p):
    ans = []
    for row in admiss[p]:
        w = (1 << p)-1
        for i in S:
            w &= row[i]
        ans.append(w)
    return ans
def forced(S):
    return [p for p in P if not any(witnesses(S,p))]

base = {0,1,4,19,29,33,38,46,52,53,55}
named = [tuple(sorted(base | {i,j})) for i in (8,12) for j in (30,39)]
named += [(0,3,5,10,14,17,28,33,39,48,54,55,56)]
for M in named:
    F = forced(M)
    print("explicit mask", M, "forced count", len(F), "first 12", F[:12])

# Construct a COVER of the unlisted masks, not a purported reconstruction.
# Only use constraints necessary for primitive step q>168. On h+dZ the
# step dq, even after removing a common square, remains a multiple of q.
forbid = set()
for shape in [(0,1,2,3),(0,1,3,4),(0,1,4,5),(0,2,3,5),(0,1,5,6),
              (0,1,2,4,7),(0,1,2,5,7),(0,1,3,7,8),(0,1,4,7,8),
              (0,13,24,33,49)]:
    for s in (shape, tuple(sorted(max(shape)-i for i in shape))):
        for d in range(1,55//max(s)+1):
            for h in range(56-d*max(s)):
                forbid.add(bits(h+d*i for i in s))
# At these lengths Table 2 lists all maximizing progressions, steps <=168.
# Other lengths here use only unconditional Q(N), not completeness.
caps = {4:3,5:4,6:4,7:4,8:4,10:4,12:5,15:5,22:6,26:7,35:8,40:9,51:10,52:11}
windows = set()
for n,k in caps.items():
    for d in range(1,55//(n-1)+1):
        for h in range(56-d*(n-1)):
            windows.add((bits(h+d*i for i in range(n)),k))
blocks = sorted(s for k in (3,4) for s in combinations(range(5),k)
                if 0 in s and not any(set(range(j,j+4))<=set(s) for j in (0,1)))
cases = []
for L,R in combinations_with_replacement(blocks,2):
    B = tuple(sorted(set(L) | {55-i for i in R}))
    b = bits(B)
    if any(b & v == v for v in forbid):
        continue
    # More than cap in a window, or not enough room OUTSIDE the window
    # to house the other required hits. Unchosen boundary indices are fixed misses.
    available = b | bits(range(5,51))
    if any((b&w).bit_count()>k or (available&~w).bit_count()+k<13 for w,k in windows):
        continue
    cases.append((L,R,B))
print("boundary cover cases",len(cases),"from",len(blocks)*(len(blocks)+1)//2)
for L,R,B in cases:
    F = forced(B)
    print(L,R,"already forced by boundary only:",len(F),F[:8])
freq = Counter(S for _,_,B in cases for S in combinations(B,6))
print("boundary sextets",len(freq),"most shared",freq.most_common(12))
(work/"inputs.json").write_text(json.dumps(dict(cases=cases,named=named,windows=sorted(windows),forbid=sorted(forbid))))
```
