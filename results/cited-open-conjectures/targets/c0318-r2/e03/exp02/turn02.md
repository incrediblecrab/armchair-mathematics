```python
from pathlib import Path
import sys, json
from fractions import Fraction
from itertools import combinations

work = Path("/tmp/ear-witness-ibn8u867")
sys.path.insert(0, str(work))
from ew import Data, cat

def check(d, cert, j):
    coverage = [Fraction(0) for _ in d.orbs]
    cost = Fraction(0)
    chords = [c for c, length in enumerate(d.lengths) if length == j]
    for pack, text in cert:
        weight = Fraction(text)
        assert weight > 0
        assert all(m in d.idx for m in pack)
        assert all(a & b == 0 for a, b in combinations(pack, 2))
        assert sum(pack) == d.full
        for c in chords:
            assert sum(Fraction(int(d.freq[d.idx[m], c]), d.w[m])
                       for m in pack) <= 1
        for m in pack:
            coverage[d.oi[m]] += weight
        cost += weight
    assert coverage == d.target and cost == cat(d.n - 3)
    print("verified n,length,packs,cost:", d.n, j, len(cert), cost, flush=True)

d13 = Data(13)
for key, cert in json.loads((work / "cert13.json").read_text()).items():
    check(d13, cert, int(key))

d14 = Data(14)
cols = d14.partition_columns()
cert = d14.certify(cols[7], 7)
if cert is not None:
    check(d14, cert, 7)
    (work / "cert14.json").write_text(json.dumps({7: cert}))
```

