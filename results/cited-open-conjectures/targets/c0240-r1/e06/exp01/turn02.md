```python
from pathlib import Path
import pickle, sys, time
from collections import Counter

work = Path("/tmp/seven_omissions_8a4f1unu")
sys.path.insert(0, str(work))
import seven

T = list(seven.templates())
for t in T:
    if len(seven.root(t)[1][0]) - 1 == 3:
        seven.scan(t, work)

counts = Counter()
models = set()
for p in sorted(work.glob("pairs_*.pkl")):
    with p.open("rb") as f:
        t, stats, survivors = pickle.load(f)
    for m, F, best in survivors:
        k = len(F[0]) - 1
        counts[k, "surviving strata"] += 1
        n, D = seven.model(m, F)
        models.add((k, n, seven.canon(n, D)))
for k, n, D in models:
    counts[k, "distinct generic models"] += 1
print("Completed templates:", len(list(work.glob("pairs_*.pkl"))), "/", len(T))
print("Survivor summary:", sorted(counts.items()))

t4, = [t for t in T if len(seven.root(t)[1][0]) - 1 == 4]
m, F = seven.root(t4)
labels, pairs = seven.comparisons(m, F, 2)
kids = list(seven.children(m, F, labels, pairs, -1))
valid = []
for M, G, i in kids:
    n, D = seven.model(M, G)
    h = (D[1] - D[0]) % n
    if len(set(D)) == 7 and sum((x+h) % n in D for x in D) == 4:
        valid.append((M, G, i))
print("Four-dimensional template:", t4, "comparisons:", len(pairs),
      "first-level components:", len(kids), "valid:", len(valid),
      "valid by comparison-index decade:", sorted(Counter(i//10 for _,_,i in valid).items()))
```
