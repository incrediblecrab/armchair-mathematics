```python
from pathlib import Path
import pickle, time, itertools
from collections import Counter
p = Path("three_weight_screen_812b.py")
assert p.is_file(), "previous screen source unavailable"
exec(p.read_text())

def representatives(E):
    perms = [p for p in itertools.permutations(range(3))
             if tuple(E.k[i] for i in p) == E.k]
    maps = [[1 << E.R.index(tuple(r[i] for i in p)) for r in E.R] for p in perms]
    def rep(m):
        return min(sum(b for i,b in enumerate(t) if m>>i&1) for t in maps)
    return {m:rep(m) for m in E.masks}

start=time.monotonic()
for k in [(6,1,1),(5,2,1),(4,3,1),(4,2,2),(3,3,2)]:
    E=Screen(k)
    reps=representatives(E)
    path=Path("tw812b_"+''.join(map(str,k))+".pickle")
    out=pickle.loads(path.read_bytes()) if path.is_file() else {}
    for m in sorted(set(reps.values())-out.keys()):
        t=E.test(m)
        out[m]=(t[0],t[1],t[2],tuple(map(float,t[3])) if t[3] else None)
        if time.monotonic()-start>270:
            break
    path.write_bytes(pickle.dumps(out))
    C=Counter((max(sum(r) for i,r in enumerate(E.R) if m>>i&1), t[0])
              for m,t in out.items())
    print(k,"tested representatives",len(out),"/",len(set(reps.values())),
          "unresolved",sorted((d,n) for (d,ok),n in C.items() if not ok),
          "vertex patterns",Counter(t[2] for t in out.values() if not t[0]).most_common(8),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>270: break
```
