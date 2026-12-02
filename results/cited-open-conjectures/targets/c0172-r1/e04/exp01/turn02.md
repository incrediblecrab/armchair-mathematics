```python
from pathlib import Path
import pickle
from collections import Counter
from time import monotonic

work = Path("/tmp/centered_disks_q1hio6fm")
exec((work/"experiment.py").read_text())
with (work/"levels.pkl").open("rb") as f:
    levels = pickle.load(f)

t = monotonic()
while len(levels[-1][0]) < 15:
    levels.append(next_level(levels[-1]))
    print("sphere order", len(levels[-1][0]), "generated", len(levels[-1]),
          "elapsed", round(monotonic()-t, 2), flush=True)
with (work/"levels15.pkl").open("wb") as f:
    pickle.dump(levels, f)

# Records are indexed by sphere order, sphere index, and deleted vertex.
# A completed sphere is checkpointed even when a time budget cuts a level short.
run = r'''
def scan(levels, records, cursor, deadline):
    for level in levels:
        n = len(level[0])
        for j in range(cursor.get(n,0), len(level)):
            if monotonic() >= deadline:
                return False
            A = level[j]
            for _,v,r,d in disks([A],lambda r,d: True):
                h,k,c = cover(A,v)
                records[n,j,v] = (r,d,h,k,c)
            cursor[n] = j+1
        print("completed order", n, "spheres", len(level),
              "disks", sum(1 for key in records if key[0]==n), flush=True)
    return True

def summarize(rows):
    a = list(rows)
    return (len(a), sum(1<<h for r,d,h,k,c in a),
            sum(k for r,d,h,k,c in a), sum(k==1 for r,d,h,k,c in a),
            max((k for r,d,h,k,c in a),default=0))
'''
(work/"scan.py").write_text(run)
exec(run)
records,cursor = {},{}
done = scan(levels,records,cursor,t+255)
with (work/"records.pkl").open("wb") as f:
    pickle.dump((records,cursor),f)
print("complete", done, "cursor", sorted(cursor.items()), "seconds", round(monotonic()-t,2))
print("group -> disks, certified face masks, verified intervals, one-interval disks, max intervals/disk")
for n in sorted(cursor):
    print("order", n, summarize(v for key,v in records.items() if key[0]==n))
for r in sorted({v[0] for v in records.values()}):
    print("rim", r, summarize(v for v in records.values() if v[0]==r))
print("hardest (order,sphere,root) -> rim,drop,faces,intervals,coloring SAT calls",
      sorted(records.items(),key=lambda z:-z[1][3])[:8])
```
