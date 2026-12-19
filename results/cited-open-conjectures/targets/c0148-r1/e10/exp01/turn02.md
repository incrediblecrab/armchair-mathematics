```python
import sys, time
from pathlib import Path
work = Path("/tmp/wilson14-kmbdmo5o")
sys.path.insert(0, str(work))
import w14 as w

batches = [
    (8, 128, [u for u in w.sources if w.grid(u)[1] == 128]),
    (32, 64, [u for u in w.sources if w.grid(u)[1] == 64]),
    (128, 32, [u for u in w.sources if w.grid(u)[1] == 32]),
]
assert sum(len(v) for _, _, v in batches) == 115
assert all(w.grid(u)[0] <= Q and w.grid(u)[1] <= T for Q,T,v in batches for u in v)
start = time.monotonic()
for Q,T,v in batches:
    for p in w.primes:
        todo = [u for u in v if not w.filename(u,p).exists()]
        if not todo:
            continue
        if time.monotonic()-start > 175:
            break
        t = time.monotonic()
        print("START", (Q,T), p, "sources", len(todo), flush=True)
        w.reconstruct(todo,p,Q,T)
        print("SAVED", p, "seconds", round(time.monotonic()-t,1), flush=True)
    else:
        continue
    break
print("COMPLETE CRT TRIPLES", sum(all(w.filename(u,p).exists() for p in w.primes) for u in w.sources), flush=True)
```
