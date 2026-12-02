```python
import time, pickle, tempfile
from pathlib import Path
from collections import Counter
base = Path('/tmp/tmpf7oty5kj_pk_seed.py')
exec(base.read_text())
driver = r'''
def initialize():
    jobs, stats = {}, {}
    for m in range(64):
        root = seed(7,m)
        stats[m] = Counter()
        if root is None:
            stats[m]['P'] = 1
            jobs[m] = []
        else:
            G,V,R = root
            jobs[m] = [(G,V,R,None,None)]
    return jobs, stats, [], [], []

def runbatch(db, seconds, cap):
    if db.exists():
        jobs, stats, deferred, stalls, wins = pickle.loads(db.read_bytes())
    else:
        jobs, stats, deferred, stalls, wins = initialize()
    pending = []
    for m,task in deferred:
        if len(task[0])+1 <= cap:
            jobs[m].append(task)
        else:
            pending.append((m,task))
    deferred = pending
    start = time.monotonic()
    visits = 0
    def save():
        with tempfile.NamedTemporaryFile(dir=db.parent,delete=False) as f:
            pickle.dump((jobs,stats,deferred,stalls,wins),f,protocol=5)
        Path(f.name).replace(db)
    while any(jobs.values()) and time.monotonic()-start < seconds:
        for m in range(64):
            if not jobs[m]:
                continue
            t = jobs[m].pop()
            G,V,R,D,M = t
            if D is not None:
                if len(G)+1 > cap:
                    deferred.append((m,t))
                    continue
                B,W = extend(G,V,M,7)
                G,V,R = B,W,R + [(D,len(G))]
            typ, rnd, move = node(G,V,R,7)
            h = stats[m]
            h[typ] += 1
            h['n'] = max(h['n'],len(G))
            h['rounds'] = max(h['rounds'],rnd)
            visits += 1
            if typ == 'B':
                D,F = move
                jobs[m].extend((G,V,R,D,M) for M in reversed(F))
            elif typ == 'U':
                stalls.append((m,G,V,R))
            elif typ == 'W':
                wins.append((m,G,R,move))
                print('exact witness',wins[-1],flush=True)
            if visits % 500 == 0:
                save()
                print('processed',visits,'seconds',round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start >= seconds:
                break
    save()
    remaining = Counter(m for m,t in deferred)
    print('mask: (branch, contradiction, max order, max deletion rounds, stalled, pending)')
    for m,h in stats.items():
        if not h['P']:
            print(m, (h['B'],h['L'],h['n'],h['rounds'],h['U'],len(jobs[m])+remaining[m]))
    print('deferred',sorted(remaining.items()),'stalls',len(stalls),'witnesses',len(wins),
          'elapsed',round(time.monotonic()-start,2),flush=True)
'''
with tempfile.NamedTemporaryFile(mode='w',suffix='_seed7_driver.py',delete=False) as f:
    f.write(driver)
    p = Path(f.name)
db = p.with_suffix('.pkl')
print('driver and checkpoint:',str(p),str(db),flush=True)
exec(driver)
runbatch(db,225,22)
```
