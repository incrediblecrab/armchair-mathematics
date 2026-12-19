```python
from pathlib import Path
from collections import Counter
import math
import subprocess
import tempfile
import time

root = Path(tempfile.gettempdir()) / "harborth18_nine_v1"
exe = root / "score"
deadline = time.monotonic() + 235
for m in (6, 7):
    seconds = int(deadline - time.monotonic())
    if seconds < 1:
        break
    subprocess.run([str(exe), str(m), str(m), str(seconds), str(root)], check=True)

def independent_score(c):
    D = [[0] * 18 for _ in range(19)]
    D[0][0] = 1
    for y, count in enumerate(c):
        for _ in range(count):
            for j in range(18, 0, -1):
                prev = D[j-1]
                for r in range(18):
                    D[j][r] += prev[(r-y) % 18]
    assert sum(D[18]) == math.comb(37, 18)
    return sum(a * (108*(r == 0) - 36*(r%9 == 0) - 24*(r%6 == 0)
                    + 8*(r%3 == 0) - 3*(r%2 == 0) + 1)
               for r, a in enumerate(D[18]))

for m in (5, 6, 7):
    paths = sorted((p for p in root.glob(f"p{m}_{m}_*") if p.suffix != ".tmp"),
                   key=lambda p: int(p.name.split("_")[-1]))
    counts = Counter()
    low = None
    samples = []
    for p in paths:
        with p.open("rb") as f:
            for i, line in enumerate(f):
                score = int(line.split(None, 1)[0])
                counts["negative" if score < 0 else "equal"] += 1
                low = score if low is None else min(low, score)
                if i == 0 and len(samples) < 6:
                    samples.append(list(map(int, line.split())))
    for score, *c in samples:
        assert len(c) == 18 and sum(c) == 37 and sum(a > 0 for a in c) == 9
        assert max(c) == m and score == independent_score(c)
    print("max", m, "completed supports", len(paths), "/ 471",
          "negative", counts["negative"], "equal", counts["equal"],
          "min", low, "independent DP matches", len(samples), flush=True)
```

