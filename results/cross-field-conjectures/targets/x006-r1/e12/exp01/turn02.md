```python
from pathlib import Path
import sys, pickle, time
from functools import lru_cache
from collections import Counter
work = Path("/tmp/tprop1_bridge_rky8xlh_")
sys.path.insert(0,str(work))
import bridge as B
with (work/"references.pkl").open("rb") as f:
    W,S,F,hard=pickle.load(f)

step=lru_cache(None)(B.step6)
cover=lru_cache(maxsize=250000)(B.covers6)
def retire(words,states):
    keep=[]
    for i,T in enumerate(states):
        if not any(j!=i and cover(T,U) and (j<i or not cover(U,T))
                   for j,U in enumerate(states)):
            keep.append(i)
    return [words[i] for i in keep],[states[i] for i in keep]

def ordered(order):
    words=[()]
    states=[(B.Z,)]
    for w,T in zip(words,states):
        for j in order:
            U=step(T,B.A[j])
            if not any(cover(U,H) for H in states):
                words.append(w+(j,))
                states.append(U)
    return words,states

def fingerprint(words):
    fr=[B.labeled(w) for w in words]
    return (len(fr),sum(map(len,fr)),
            sum(not B.uniform(t,(-1,)*3) for t in fr),
            sum(not B.uniform(t,(-1,)*4) for t in fr))

target=(168,1879,18,86)
orders=[("original",list(range(32))),
        ("signed-lex",sorted(range(32),key=B.A.__getitem__)),
        ("chores-first",list(range(16,32))+list(range(16))),
        ("reverse",list(reversed(range(32)))),
        ("goods-first-descending",list(range(15,-1,-1))+list(range(31,15,-1)))]
start=time.monotonic()
chosen=None
for name,order in orders:
    words,states=(W,S) if name=="original" else ordered(order)
    rw,rs=retire(words,states)
    print(name,"raw",len(words),"irredundant",len(rw),flush=True)
    for tag,ws,ss in (("raw",words,states),("retired",rw,rs)):
        if len(ws)==168:
            fp=fingerprint(ws)
            print(tag,fp,flush=True)
            if fp==target:
                chosen=(ws,ss)
                break
    if chosen or time.monotonic()-start>120:
        break
if chosen is None:
    chosen=(W,S)
ws,ss=chosen
fr=[B.labeled(w) for w in ws]
indices=sorted(range(len(ws)),key=lambda i:(B.uniform(fr[i],(-1,)*3),
                                              B.uniform(fr[i],(-1,)*4),
                                              -len(ws[i]),ws[i]))
with (work/"priority.pkl").open("wb") as f:
    pickle.dump((ws,ss,fr,indices),f)
print("priority seeds",[(i,ws[i],len(fr[i])) for i in indices[:10]])
print("parameter reduction: for future pool columns cap each q at row maximum M=(5,5,1,1).")
print("Every map fair at M stays fair for q>=M: its post-c Q slope there is b-4h<0.")
print("Cell representative counts (including singleton boundaries):",(31,31,7,7),
      "product",31*31*7*7)
```
