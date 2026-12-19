```python
import sys, pathlib, time, json
from collections import Counter
work = pathlib.Path("/tmp/p8joint-9q4vj8qj")
sys.path.insert(0,str(work))
import joint as j

start=time.monotonic()
rows={}
for m in range(1024):
    rows[m]=j.root(m)
(work/"roots.json").write_text(json.dumps(rows))
print("root census",Counter(v[0] for v in rows.values()))
print("joint-only masks",[m for m,v in rows.items() if v[0]=="joint"])
print("minimum size before -> after among open",
      sorted(Counter((v[1],v[2]) for v in rows.values() if v[0]=="open").items()))
print("seconds",round(time.monotonic()-start,2),flush=True)

for m in (31,55,1023):
    g=j.seed(m)
    M,d=j.domains(g,j.states0)
    p,t=j.propagate(g,d)
    move=min(M,key=lambda v:(p[v[:2]].bit_count(),d[v[:2]].bit_count(),v[0],v[3],v[2]))
    r,s,C,D=move
    A=list(j.bits(p[r,s]))
    print("branch",m,"C,r,D",C,r,D,"domain",A,flush=True)
    for a in A:
        t0=time.monotonic()
        h=j.extend(g,a)
        M1,d1=j.domains(h,j.states0+((D,12),))
        p1,tr=j.propagate(h,d1)
        print(" child",a,"min pre/post",min(x.bit_count() for x in d1.values()),
              min(x.bit_count() for x in p1.values()),"rounds",tr,
              "sec",round(time.monotonic()-t0,2),flush=True)
```
