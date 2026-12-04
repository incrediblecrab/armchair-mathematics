```python
from collections import Counter
from functools import reduce
from itertools import combinations_with_replacement
from operator import xor
import numpy as np

w, r = 4, 9

def transfer(base, original, flip):
    sites = [list(base) for _ in range(r)]
    sites[0][sites[0].index(original)] ^= flip
    s = 0
    for i, site in enumerate(sites):
        for m in site:
            s ^= ((m << i) | (m >> (r-i))) & ((1 << r)-1)

    n, degree = 1 << w, 2*r
    assert 16**r * 3**r * n < 2**63
    dp = np.zeros((n, n, degree+1), dtype=np.int64)
    dp[np.arange(n), np.arange(n), 0] = 1
    for i, site in enumerate(sites):
        opts = Counter((reduce(xor, (m for j,m in enumerate(site) if J >> j & 1), 0),
                        J.bit_count()) for J in range(16))
        nxt = np.zeros_like(dp)
        for p in range(n):
            for (b, j), mult in opts.items():
                c = p ^ b
                x = (c ^ (s >> i)) & 1
                d = j + 2*(1-x)
                nxt[:, c >> 1, d:] += mult * 3**x * dp[:, p, :degree+1-d]
        dp = nxt
    return s, int(np.trace(dp[:,:,degree]))

for base, m, f, expected in [
    ((1,7,11,25),1,24,1985861495007),
    ((7,21,21,21),21,18,385951359303),
    ((9,19,21,27),27,18,1940120719770),
    ((7,9,17,27),27,18,1940067814362),
    ((9,9,9,9),9,18,385736745240)
]:
    s, N = transfer(base, m, f)
    assert N == expected
    print("16-state trace", base, m, f, "total-column XOR", s, "N36", N)

# A quartet in an unwrapped block remains a quartet after reducing
# coordinates cyclically, even when some mask bits wrap through site zero.
# Use sites 1,...,8, none of which contains the modified column.
def pristine_quartet(base):
    pairs, cols = {}, []
    for i in range(1,9):
        for m in base:
            v, k = m << i, len(cols)
            for j,u in enumerate(cols):
                bucket = pairs.setdefault(u ^ v, [])
                for a,b in bucket:
                    if j not in (a,b) and k not in (a,b):
                        ids = (a,b,j,k)
                        labels = tuple((1+t//4,t%4) for t in ids)
                        assert len(set(labels)) == 4
                        assert reduce(xor, (base[t] << h for h,t in labels)) == 0
                        return i, labels
                bucket.append((j,k))
            cols.append(v)
    return 0, ()

hists, examples = {}, {}
for base in combinations_with_replacement(range(1,32,2), 4):
    stop, cert = pristine_quartet(base)
    tags = ["anchored"]
    if sum(m.bit_count() for m in base)%2 == 0:
        tags.append("pristine_XOR_zero")
    if all(m.bit_count()%2 for m in base):
        tags.append("all_odd_weight")
    for tag in tags:
        for pool in (["multisets","distinct"] if len(set(base)) == 4 else ["multisets"]):
            key = (tag,pool)
            hists.setdefault(key,Counter())[stop] += 1
            examples.setdefault((key,stop),(base,cert))

for key,hist in sorted(hists.items()):
    print(key,"minimum pristine block length (0=not found):",dict(sorted(hist.items())),
          "longest successful example:",examples[key,max(hist)])
    if 0 in hist:
        print("first unresolved pristine block:",examples[key,0])
```
