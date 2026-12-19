```python
from pathlib import Path
import sys, time
work = Path("/home/runner/work/_temp/w/hive_tangent_bwf1s3c0")
sys.path.insert(0, str(work))
from tangent import *

V,I,B,A,H = hive(5)
R,P = geometry(A)
np.savez_compressed(work/"rank5.npz", R=R, P=P)
idx = MoveIndex(A, itertools.chain(itertools.product(range(-2,3), repeat=len(I)), R))
print("rank 5: sites, rhombi, oriented rays, planes, indexed moves:",
      len(I),len(A),len(R),len(P),len(idx.U), flush=True)

def split_bounds(l, h, cap):
    dif = [l[a]-l[b] for a,b in h]
    if min(dif)==max(dif):
        return ()
    out = set()
    for delta in range(min(dif),max(dif)+1):
        m = list(l)
        for a,b in h:
            m[a] = min(cap,max(l[a],l[b]+delta))
            m[b] = min(cap,max(l[b],l[a]-delta))
        m = tuple(m)
        if m==l:
            return ()
        out.add(m)
    return tuple(sorted(out))

def classify(l, r):
    bits = idx.allowed(l)
    if bits.bit_count() >= 3:
        return "four"
    if r is not None and in_span(r,idx.vectors(bits)):
        return "ray spanned"
    return "open"

stats = Counter()
unresolved = []
root = Counter()
for kind,objects in (("ray",R),("plane",P)):
    for i,obj in enumerate(objects):
        r = obj if kind=="ray" else None
        l = tuple(map(int,A@obj<0 if r is not None else obj))
        root[kind,classify(l,r)] += 1
        stack,seen = [l],set()
        while stack:
            l = stack.pop()
            if l in seen: continue
            seen.add(l)
            verdict = classify(l,r)
            if verdict!="open":
                stats[kind,verdict] += 1
                continue
            options = [q for h in H if (q:=split_bounds(l,h,idx.cap))]
            if not options:
                unresolved.append((kind,i,l))
                stats[kind,"unresolved"] += 1
                continue
            branch = min(options,key=lambda q:(len(q),-min(sum(m) for m in q)))
            stats[kind,"split"] += 1
            stack.extend(branch)
print("before hexagon propagation:",dict(root))
print("after propagation:",dict(stats))
print("first unresolved:",unresolved[:2])
import json
(work/"open5.json").write_text(json.dumps(unresolved))
```
