```python
import sys, time, itertools
from collections import Counter
from pathlib import Path
import numpy as np

work = Path("/tmp/mc3repair_m7btfz0h")
sys.path.insert(0, str(work))
import repair as r

start = time.monotonic()
deadline = start + 255

def clone_trials(t):
    w = r.seed(t)
    C = r.coreblue(w)
    n = len(w)
    q = 2*t+1
    assert int(r.dp(C)[0][:,-1].max()) == q
    best = Counter()
    for g in range(n+1):
        ids = np.r_[np.arange(g), 0, np.arange(g,n)]
        M = C[np.ix_(ids,ids)].copy()
        b = n+1
        for a in dict.fromkeys(w[max(0,g-1):min(n,g+1)]+"ABCDE"):
            v = C[w.index(a),ids]
            M[g,:] = M[:,g] = v
            M[g,g] = True
            top = int(r.dp(M)[0][:,-1].max())
            b = min(b,top)
            if b == q+1:
                break
        assert b >= q+1
        best[b-q] += 1
    return best

clone_total = Counter()
for t in range(2,33):
    clone_total.update(clone_trials(t))
print("Seed: attainable excess over q using one unmodified C5 clone per gap:",
      sorted(clone_total.items()), flush=True)

def binary_orders(x,y,a,b):
    words = {x*a+y*b, y*b+x*a}
    for u,v,h,k in [(x,y,a,b),(y,x,b,a)]:
        m = min(h,k)
        s = (u+v)*m + u*(h-m) + v*(k-m)
        words.update([s,s[::-1]])
    return sorted(words)

def variants(t):
    counts = Counter(r.seed(t))
    out = set()
    for p,h in itertools.combinations(r.pairs,2):
        if set(p)&set(h):
            continue
        lone, = set(counts)-set(p+h)
        X = binary_orders(*p, *(counts[a] for a in p))
        Y = binary_orders(*h, *(counts[a] for a in h))
        for x,y in itertools.product(X,Y):
            for parts in itertools.permutations((x,y,lone*counts[lone])):
                out.add("".join(parts))
    return sorted(out)

total = Counter()
done = []
for t in range(2,33):
    words = variants(t)
    tally = Counter()
    for j,w in enumerate(words):
        if time.monotonic() >= deadline:
            break
        status,stats = r.search(w,t,deadline)
        if status == "HIT":
            print("COUNTEREXAMPLE",stats,flush=True)
            raise SystemExit
        if status == "LIMIT":
            print("LIMIT in word",t,j,w,stats,flush=True)
            break
        tally[status] += 1
        if status == "UNSAT":
            tally["sat_gaps"] += stats["gaps"]
            tally["models"] += stats["models"]
            tally["cuts"] += stats["cuts"]
    complete = tally["CORE"] + tally["UNSAT"] == len(words)
    if complete:
        done.append(t)
    total.update(tally)
    print("three-block",t,len(words),dict(tally),"complete",complete,
          "seconds",round(time.monotonic()-start,2),flush=True)
    if not complete:
        break
print("three-block total",done,dict(total),flush=True)
```
