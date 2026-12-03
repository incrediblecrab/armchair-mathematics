```python
from pathlib import Path
import importlib.util, json, time
from collections import Counter

work=Path("/tmp/p6-six-2zqqvqrd")
old=work/"six.py"
if old.exists():
    old.rename(work/"p6cores.py")
p=work/"p6cores.py"
src=p.read_text().replace("assert len(atlas)==111",
                         "assert len(atlas)==112 and sum(g.number_of_edges()<15 for g in atlas.values())==111")
p.write_text(src)
spec=importlib.util.spec_from_file_location("p6cores",p)
m=importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

start=time.monotonic()
records,stats=m.enumerate_cores()
(work/"records.json").write_text(json.dumps(records))
print("ENUMERATION", sorted(stats.items()),flush=True)
results=[]
for i,w,sz,tag in records:
    if time.monotonic()-start>235: break
    ans=m.classify(i,w)
    results.append((i,w,tag,ans))
    if len(results)%100==0:
        (work/"results.json").write_text(json.dumps(results))
        print("progress",len(results),round(time.monotonic()-start,1),flush=True)
(work/"results.json").write_text(json.dumps(results))
print("CLASSIFIED",len(results),"of",len(records),
      sorted(Counter((tag,ans[0]) for i,w,tag,ans in results).items()))
surv=[(i,w,tag,ans[1:]) for i,w,tag,ans in results if ans[0]=="survives_relaxation"]
print("SURVIVING D COUNTS",sorted(Counter(i for i,w,tag,a in surv).items()))
print("FIRST SURVIVORS (atlas id, private-edge mask, class, min row / types / state history)",surv[:15])
print("SECONDS",round(time.monotonic()-start,2))
```
