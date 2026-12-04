```python
from pathlib import Path
from ast import literal_eval
from collections import Counter
from time import monotonic

work = Path("fold8211-i5cf4ti7")
exec(compile((work/"solver.py").read_text(), str(work/"solver.py"), "exec"))
old = [literal_eval(line) for line in (work/"records.txt").read_text().splitlines()]
todo = sorted((r for r in old if r[1]=="deferred"),
              key=lambda r: (r[4][2],r[4][1],r[0]))
start = monotonic()
done, pending = [], []
for t,_,_,_,_ in todo:
    if monotonic()-start > 225:
        pending.append(t)
        continue
    s,p,st,detail = solve(t,side_cap=4900000,state_cap=180000)
    if s=="deferred":
        pending.append(t)
    else:
        done.append((t,s,p,st,detail))
        if s!="empty":
            print("integer outcome",t,s,detail,flush=True)
(work/"round3.txt").write_text("\n".join(map(repr,done)))
(work/"pending3.txt").write_text(" ".join(map(str,sorted(pending))))
print("additional completed by stage",sorted(Counter((s,len(st)) for _,s,_,st,_ in done).items()))
print("remaining",len(pending),sorted(pending),"elapsed",round(monotonic()-start,2))
for t in sorted(pending):
    es = ends[bisect_left(ends,t):][:5]
    print(t,[(e,by_end[e]) for e in es])

# Locate sparse modular constraints touching the hard intervals, even if
# some additional columns outside the interval have to be left free.
primes = list(map(int,primerange(2,4094)))
for t in sorted(pending):
    if t-1 in pending:
        continue
    e = ends[bisect_left(ends,t)]
    strips = []
    for p in primes:
        for name,row in (("B",B),("H",H)):
            rr = (N if name=="B" else N-2) % p
            if rr > 40 and p>97:
                continue
            inside = [i for i in range(t,e+1) if row[i]%p]
            if not inside:
                continue
            outside = []
            for i in range(e+1,K+1):
                if row[i]%p:
                    outside.append(i)
                    if len(outside)>6:
                        break
            if len(outside)<=6:
                strips.append((len(outside),p,name,inside,outside))
    print("extra sparse rows",t,sorted(strips)[:6],flush=True)
```
