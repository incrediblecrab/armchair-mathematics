```python
from pathlib import Path
import sys, time
from itertools import product
from collections import Counter
work = next(Path(".").glob("hubdisk-*/hubdp.py")).resolve().parent
sys.path.insert(0,str(work))
import hubdp as d

src = r'''
import hubdp as d
from functools import lru_cache

# Work with guarantees: an output supply may be weakened, never enlarged.
weak = d.Table(sum(d.one[j] for j,(v,s,c,e) in enumerate(d.S)
                   if (v,s)==(u,r) and c&a==c and e&b==e)
               for u,r,a,b in d.S)
def down(t): return d.lift(lambda i:d.img(weak,t.rows[i]))
def meet(t,w): return d.Table(a&b for a,b in zip(t.rows,w.rows))
def size(t): return sum(t.rows[i].bit_count()*len(o) for i,o in d.orbits.items())
def le(t,w): return all(t.rows[i]&~w.rows[i]==0 for i in d.orbits)
def mm(ts):
    it = iter(ts)
    t = next(it)
    for w in it: t=meet(t,w)
    return t

# Progress >=4 is enough to close a simple rim. Generate ALL R^k C
# by equality of the exact R^k powers, not a length cutoff.
def terminals():
    seen={}
    ks=[]
    t=d.I
    k=0
    while (min(4,k),t.rows) not in seen:
        seen[min(4,k),t.rows]=k
        ks.append((min(4,k),down(d.mul(t,d.C))))
        t=d.mul(t,d.R)
        k+=1
    return ks,seen[min(4,k),t.rows]
term,start=terminals()
E={p:mm(t for q,t in term if q==p) for p in range(5)}
def trace(t):
    return sum(len(orb) for i,orb in d.orbits.items() if t.rows[i]&d.one[i])
def closure_paths():
    # Simultaneous inductive lower bounds by total rim progress.
    H=E.copy()
    for r in range(100):
        B=H.copy()
        for p,t in H.items():
            for q,w in E.items():
                k=min(4,p+q)
                B[k]=meet(B[k],d.mul(t,w))
        if all(B[k].rows==H[k].rows for k in H): return B,r
        H=B
    raise RuntimeError("no stabilization")
'''
(work/"invar.py").write_text(src)
import invar as a
start=time.monotonic()
print("terminal power first repetition",len(a.term),"returns to",a.start,
      "sizes",[(p,a.size(t)) for p,t in a.term])
H,r=a.closure_paths()
print("paths, meet-extension rounds",r,"sizes",[a.size(H[p]) for p in H],
      "trace",[a.trace(H[p]) for p in H])
print("composition losses (progress classes, missing representative row entries)")
loss=lambda t,w:sum((t.rows[i]&~w.rows[i]).bit_count() for i in d.orbits)
print([(p,q,loss(H[min(4,p+q)],d.mul(H[p],H[q]))) for p,q in product(range(5),repeat=2)
       if not a.le(H[min(4,p+q)],d.mul(H[p],H[q]))])
for hub,arity in [(False,2),(True,3)]:
    losses=Counter()
    bad=[]
    for ps in product(range(5),repeat=arity):
        k=min(4,sum(ps))
        w=a.down(d.face([H[p] for p in ps],hub))
        z=loss(H[k],w)
        losses[k,z==0]+=1
        if z: bad.append((z,ps,a.size(w)))
    print("hub",hub,"counts by progress, containment",dict(losses),
          "worst misses",sorted(bad,reverse=True)[:6],flush=True)
print("seconds",round(time.monotonic()-start,2))
```
