```python
from pathlib import Path
from itertools import product
from collections import Counter
from time import monotonic
import numpy as np

work = Path("/tmp/lr8_defect_32t6az90")
src = (work/"engine.py").read_text()
z = np.load(work/"horn.npz")
H,K = z["H"],z["K"]

# Compress identical gap-coefficient vectors once, not once per deficit.
order = np.zeros((7,14),dtype=np.int16)
for j in range(7):
    order[j,j] = order[j,j+7] = 1
V,inv = np.unique(np.vstack((H,order)),axis=0,return_inverse=True)
perm = np.argsort(np.count_nonzero(V,axis=1),kind="stable")
V = V[perm]
inv = np.argsort(perm)[inv]
ii = np.argsort(inv,kind="stable")
starts = np.r_[0,1+np.flatnonzero(np.diff(inv[ii]))]
def bounds(ds):
    diff = np.diff((0,)+ds).astype(np.int16)
    raw = np.r_[2-K@diff,-np.diff(diff)]
    f = np.maximum.reduceat(raw[ii],starts)
    ok = f>0
    return diff,V[ok],f[ok]

a = src.index("    diff=np.diff")
b = src.index("    stats=Counter()",a)
src = src[:a]+"    diff,A,rhs=bounds(ds)\n"+src[b:]
# If lambda's first gap is >=2, apply the first-turn argument with
# lambda and mu exchanged. Four delayed-one profiles on the exchanged
# boundary suffice, whether or not they realize the original Q.
needle = "            ws=tableaux(ds,g)"
src = src.replace(needle,'''            if g[0]>=2:
                js=[j for j in range(7) if g[7+j]]
                nr=len(js)*(len(js)-1)//2+sum(g[j+7]>=2 for j in js)
                if nr>=4:
                    sat.add_clause([-L[0][1]]+
                                   [-L[j+7][min(g[j+7],2)-1] for j in js])
                    stats["exchanged-profile orthants"]+=1
                    continue
'''+needle)
exec(src)
assert len(V)==len(starts)
rng=np.random.default_rng(1408)
for _ in range(8):
    ds=tuple(map(int,rng.integers(2,8,7)))+(0,)
    d,A,f=bounds(ds)
    raw=np.r_[2-K@d,-np.diff(d)]
    for _ in range(16):
        g=rng.integers(0,6,14,dtype=np.int16)
        assert np.all(A@g>=f)==np.all(np.vstack((H,order))@g>=raw)

# A 1-based rank-one Weyl slack is lambda_2+mu_1-nu_2
# = (mu_1-mu_2)+delta_2-delta_1. It must be >=2, so delta_2=2
# is impossible for BOTH remaining first mu gaps. All deltas are >=2.
start=monotonic()
tot=Counter()
records=[]
for mx in range(4,8):
    shell=Counter()
    profiles=0
    low=[]
    for tail in product(range(2,mx+1),repeat=6):
        if max(tail)!=mx: continue
        profiles+=1
        ds=(2,)+tail
        if tail[0]==2:
            shell["first Weyl inequality"]+=1
            continue
        result,cs=check(ds,H,K,start+232)
        if result!="exhausted":
            print("stopping:",ds,result,cs,flush=True)
            break
        records.append(ds)
        shell["SAT-exhausted profiles"]+=1
        shell.update(cs)
        if any(k.startswith("exact base count") for k in cs): low.append((ds,cs))
    print("max delta",mx,"visited",profiles,"statistics",dict(shell),
          "low-count profiles",low[:4],"elapsed",round(monotonic()-start,1),flush=True)
    tot.update(shell)
    if monotonic()>start+230 or result!="exhausted": break
(work/"completed_deficits.txt").write_text("".join(" ".join(map(str,d))+"\n" for d in records))
print("Totals:",dict(tot),"persisted complete SAT profiles:",len(records),flush=True)
```
