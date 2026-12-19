```python
from pathlib import Path
from collections import Counter
from time import monotonic

src = Path("/tmp/distance_swap_42_4y_g0/experiment.py").read_text()
def replace_once(old, new):
    global src
    assert src.count(old) == 1
    src = src.replace(old, new)

# Retain every operation whose certified gap might be at most 1/32.
replace_once(
    "threshold = (c0[2]*norm - c0[3]*base)//c0[3]",
    "threshold = ((32*c0[2]+c0[3])*norm - 32*c0[3]*base)//(32*c0[3])"
)
a = src.index("        if t not in seen_result:")
b = src.index("    # The stabilizer", a)
src = src[:a] + r'''
        if t not in seen_result:
            seen_result[t] = None
            for m,(ln,ld,un,ud) in powers(t):
                if m == 48 and 48 not in cb:
                    cb[48] = next(v for j,v in powers(full[0]) if j == 48)
                cl,cd,cu,ce = cb.get(m,c0)
                if 32*(ln*ce-cu*ld) > ld*ce:
                    break
                if m == 48:
                    assert ln*ce > cu*ld, (n,k,p,a,q,b)
                    scale = 10**12
                    def down(i,j): return i*scale//j
                    def up(i,j): return -((-i*scale)//j)
                    seen_result[t] = (
                        down(ln*ce-cu*ld,ld*ce),up(un*cd-cl*ud,ud*cd),
                        down(cl,cd),up(cu,ce),down(ln,ld),up(un,ud))
                    break
        if seen_result[t] is not None:
            records.append((*seen_result[t],n,k,p,a,q,b))
        ct[kind+'_checked'] += 1

''' + src[b:]
ns = {}
exec(compile(src,"swap_gap_audit","exec"),ns)

rows = {k:[] for k in (3,4,6)}
tic = monotonic()
for n in range(4,1025):
    for k in rows:
        if n > k:
            _, found = ns["experiment"](n,k)
            rows[k].extend(found)
    if n % 256 == 0:
        print("through",n,"seconds",round(monotonic()-tic,1),flush=True)

print("Intervals are integer endpoints divided by 10^12.")
print("row = gapLo,gapHi,CLo,CHi,TLo,THi,n,degree,p,a,q,b; b=-1 means empty")
for k, allrows in rows.items():
    for kind in ("move","swap"):
        selected = [r for r in allrows if (r[-1] == -1) == (kind == "move")]
        if not selected:
            print(k,kind,"all nonisomorphic gaps > 1/32")
            continue
        winner = min(selected,key=lambda r:r[1])
        overlap = [r for r in selected if r[0] <= winner[1]]
        separate = [r[0] for r in selected if r[0] > winner[1]]
        print(k,kind,"retained",len(selected),"best",winner,
              "overlapping",len(overlap),
              "next gap lower bound",min(separate+[10**12//32]))
        if len(overlap) > 1:
            print("overlapping operations",[r[6:] for r in overlap[:12]])
```
