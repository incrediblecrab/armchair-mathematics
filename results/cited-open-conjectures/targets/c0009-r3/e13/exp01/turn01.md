```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import json

# Circular order is v,s0,...,s(d-1). Cut t gives the linear order
# s_t,...,s_(d-1),v,s0,...,s_(t-1). Keep t=0 and t=d separately.
out = Path(mkdtemp(prefix="rank94-", dir="."))
survivors = []
traversal = (0, 8, 1, 7, 2, 6, 3, 5, 4)
orientations = (traversal, tuple(8 - i for i in traversal))

for na, nb in [(8, 8), (8, 7), (7, 8)]:
    d = na + nb
    words = []
    for aset in combinations(range(d), na):
        aset = set(aset)
        w = "".join("A" if i in aset else "B" for i in range(d))
        free = matched = 0
        for c in w:
            if c == "A":
                free += 1
            elif free:
                free -= 1
                matched += 1
        if matched == d - 8:
            words.append(w)
    assert len(words) == 1430

    # Bit h denotes word h. A pair i<j can be blue only for A_i B_j.
    allw = (1 << len(words)) - 1
    A = [sum(1 << h for h, w in enumerate(words) if w[i] == "A")
         for i in range(d)]
    red = [[0] * d for _ in range(d)]
    for i, j in combinations(range(d), 2):
        red[i][j] = red[j][i] = allw ^ (A[i] & (allw ^ A[j]))

    per_cut = []
    reasons = Counter()
    begin = len(survivors)
    for t in range(d + 1):
        order = list(range(t, d)) + list(range(t))
        bad = [0, 0]
        # v has no red edge to S, so no forced red traversal can use v.
        for nine in combinations(order, 9):
            for h, p in enumerate(orientations):
                witness = allw
                for u, z in zip(p, p[1:]):
                    witness &= red[nine[u]][nine[z]]
                    if not witness:
                        break
                bad[h] |= witness

        good = allw ^ (bad[0] | bad[1])
        per_cut.append(good.bit_count())
        reasons["identity_only"] += (bad[0] & ~bad[1]).bit_count()
        reasons["reflection_only"] += (bad[1] & ~bad[0]).bit_count()
        reasons["both"] += (bad[0] & bad[1]).bit_count()
        while good:
            bit = good & -good
            survivors.append((words[bit.bit_length() - 1], t))
            good ^= bit

    branches = survivors[begin:]
    assert len(branches) + sum(reasons.values()) == 1430 * (d + 1)
    print(f"A={na} B={nb}: 1430 matching-feasible words, "
          f"{len(branches)} surviving word/cuts on {len(set(w for w,t in branches))} words")
    print("survivors at each cut t=0,...,d:", per_cut)
    print("forced-red rejections:", dict(reasons))
    print("surviving branches starting with B (not realizable as longest-path ranks):",
          sum(w.startswith("B") for w, t in branches))

data = json.dumps(survivors, separators=(",", ":")).encode("ascii")
file = out / "survivors.json"
file.write_bytes(data)
print("All surviving branches, including both end cuts:", len(survivors))
print("Artifact:", file, "SHA-256:", sha256(data).hexdigest())
```
