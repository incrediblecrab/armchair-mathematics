```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/offset_chow_xl2ifky6")
runner = r'''
from pathlib import Path
from functools import lru_cache
from collections import Counter
import pickle, sqlite3, time, resource
import engine as E

work = Path(__file__).resolve().parent
order = pickle.loads((work/"order.pkl").read_bytes())
small_rules, small_kernels = E.rules, E.kernels
big_rules = lru_cache(192)(small_rules.__wrapped__)
big_kernels = lru_cache(512)(small_kernels.__wrapped__)
E.rules = lambda state: (big_rules if state[0]==5 else small_rules)(state)
E.kernels = lambda n,b: (big_kernels if n==5 else small_kernels)(n,b)

def run(seconds=245):
    db = sqlite3.connect(work/"offset.sqlite")
    db.execute("create table if not exists results (s integer,t integer,b integer, data blob not null, primary key(s,t,b))")
    done = set(db.execute("select s,t,b from results"))
    start = mark = time.monotonic()
    initial = len(done)
    for _,_,s,t in order:
        for b in sorted(set(E.labelmap(s,t).values())-{0}):
            if (s,t,b) in done: continue
            state = E.lift(s,t,b)
            rows = []
            for d in range(5,13):
                g = E.gamma(d-1,state)
                cert = E.sturm(g)
                rows.append((g,cert))
            db.execute("insert into results values(?,?,?,?)",(s,t,b,pickle.dumps(rows)))
            db.commit()
            done.add((s,t,b))
            bad = [(d,g,c) for d,(g,c) in enumerate(rows,5) if c[1] != c[2]+int(c[3]>0)]
            if bad:
                print("DEFICIT", E.points(s),E.points(t),E.points(b),bad,flush=True)
                db.close()
                return
            now = time.monotonic()
            if now-mark > 50:
                print("completed offset orbits",len(done),"/ 5848; elapsed",round(now-start),
                      "peak MiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,flush=True)
                mark=now
            if now-start>=seconds: break
        else: continue
        break
    counts = Counter()
    best = None
    for s,t,b,p in db.execute("select s,t,b,data from results"):
        for d,(g,c) in enumerate(pickle.loads(p),5):
            counts[d,c] += 1
            q = (E.ratio(g),d,s,t,b)
            if best is None or q<best: best=q
    print("new, total orbits:",len(done)-initial,len(done),"exact certificate counts:",sorted(counts.items()))
    if best:
        v,d,s,t,b = best
        print("smallest approximate adjacent ratio (diagnostic only):",v,d,E.points(s),E.points(t),E.points(b))
    db.close()
'''
(work/"offset_run.py").write_text(runner)
sys.path.insert(0,str(work))
import offset_run
offset_run.run()
```
