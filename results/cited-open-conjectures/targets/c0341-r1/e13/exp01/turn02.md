```python
from pathlib import Path
import sys, pickle, time, collections

wd = Path("/tmp/square9_l1go8yze")
sys.path.insert(0, str(wd))
import disk

worker = r'''
import time, pickle
from collections import Counter
from pathlib import Path
import disk

wd = Path(__file__).parent

def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_bytes(pickle.dumps(data, protocol=5))
    tmp.replace(path)

def generate(deadline):
    path = wd/"frontier.pickle"
    out = wd/"cores7.pickle"
    if out.exists():
        return True
    N, lim = 7, 15
    if path.exists():
        levels, found, m = pickle.loads(path.read_bytes())
    else:
        levels, found, m = [{} for _ in range(lim+1)], [], 3
        for n in range(3,N+1):
            a = tuple(range(0,2*n,2))
            H = disk.Map((a,tuple(t^1 for t in reversed(a))))
            levels[n][H.canon()] = H
    while m <= lim:
        while levels[m]:
            if time.monotonic() >= deadline:
                save(path, (levels,found,m))
                print("Saved frontier at", m, "edges;", len(found), "seven-vertex cores", flush=True)
                return False
            _, H = levels[m].popitem()
            if H.n == N:
                found.append(H.faces)
            F = H.faces
            for fi,f in enumerate(F):
                for i,j in disk.combinations(range(len(f)),2):
                    for L in range(1,min(1+N-H.n,lim-m)+1):
                        if L == 1 and (j-i == 1 or j-i == len(f)-1):
                            continue
                        a = tuple(range(2*m,2*(m+L),2))
                        G = disk.Map(F[:fi]+F[fi+1:]+(
                            f[i:j]+tuple(t^1 for t in reversed(a)),
                            a+f[j:]+f[:i]))
                        if max(map(len,G.star)) <= 9:
                            key = G.canon()
                            if key not in levels[m+L]:
                                levels[m+L][key] = G
        print("Completed core edge level", m, "cumulative seven-vertex cores", len(found), flush=True)
        m += 1
    save(out, found)
    return True

def check(deadline):
    maps = pickle.loads((wd/"cores7.pickle").read_bytes())
    path = wd/"progress.pickle"
    if path.exists():
        i,tally,fails = pickle.loads(path.read_bytes())
    else:
        i,tally,fails = 0,Counter(),[]
    checkpoint = time.monotonic()
    while i < len(maps) and time.monotonic() < deadline:
        t, bad = disk.examine(7,[disk.Map(maps[i])])
        tally.update(t)
        fails.extend(bad)
        i += 1
        if time.monotonic() >= checkpoint+25:
            save(path,(i,tally,fails))
            print("Checked", i, "/", len(maps), dict(tally), flush=True)
            checkpoint = time.monotonic()
    save(path,(i,tally,fails))
    print("Final checkpoint", i, "/", len(maps), dict(tally), "first failed states:", fails[:2], flush=True)
'''
(wd/"worker.py").write_text(worker)
import worker
deadline = time.monotonic() + 260
if worker.generate(deadline):
    worker.check(deadline)
```
