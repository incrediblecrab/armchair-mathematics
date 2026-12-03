```python
import sys, time
from pathlib import Path
wdir = Path("/tmp/p6-pins-tl4ph291")
sys.path.insert(0,str(wdir))
src = r'''
from pins import *
from collections import Counter

rootC=(1,2,3)
ev=(0,2,4)
od=(1,3,5)

def demands(g,required):
    n=g.n
    pm=(1<<n)-1
    req={(g.idx[tuple(sorted(c))],r) for c,r in required}
    active=list(req)
    seen=set()
    # In a connected graph an empty opening wins from every position:
    # walk to that opening, then play its winning strategy.
    for j,q in enumerate(g.W):
        if not q:
            return False,(),("empty",g.C[j])
        if q.bit_count()==1 and q & pm:
            z=(j,q.bit_length()-1)
            if z not in req:
                req.add(z); active.append(z)
    while active:
        j,r=active.pop()
        if not g.W[j]>>r&1:
            return False,(),("state",g.C[j],r)
        for k in g.M[j]:
            d=g.R[r] & g.W[k]
            if not d:
                return False,(),("reply",g.C[k],r)
            if d.bit_count()==1 and d & pm:
                z=(k,d.bit_length()-1)
                if z not in req:
                    req.add(z); active.append(z)
            seen.add((k,d))
    seen.update(enumerate(g.W))
    satisfied=[0]*len(g.C)
    for k,r in req:
        satisfied[k] |= 1<<r
    pending=[(k,d) for k,d in seen if not d & satisfied[k]]
    # Select a demand; prefer few branches and then demands forcing a new vertex.
    if not pending:
        return True,tuple((g.C[k],r) for k,r in sorted(req)),None
    k,d=min(pending,key=lambda e:(e[1].bit_count(),(e[1]&pm).bit_count(),g.C[e[0]],e[1]))
    opts=tuple((i if i<n else g.T[i-n],i>=n) for i in bits(d))
    return True,tuple((g.C[k],r) for k,r in sorted(req)),(g.C[k],opts)

def start(x,y):
    return add(add(cycle,x),64+y),((rootC,5),(ev,6),(od,7))

def extend(H,required,at,opt):
    t,new=opt
    return (add(H,t) if new else H), required+((at,len(H) if new else t),)
'''
(wdir/"demand.py").write_text(src)
from demand import *
t0=time.monotonic()
for x,y in [(34,5),(34,21),(42,0),(42,5),(42,21)]:
    H,req=start(x,y)
    stack=[(H,req,())]
    stats=Counter()
    while stack and time.monotonic()-t0<245:
        h,q,trail=stack.pop()
        g=Game(h)
        ok,R,b=demands(g,q)
        if not ok:
            stats["closed"]+=1
            if len(trail)<3: print("closed",x,y,trail,b,flush=True)
            continue
        if b is None:
            print("PIN-ONLY STRATEGY",x,y,trail,flush=True)
            break
        c,op=b
        stats[len(trail),len(op)]+=1
        if not trail or all(k==0 for k,_ in trail):
            print("node",x,y,trail,"required",len(R),"move",c,"options",op[:12],
                  "of",len(op),"types",len(g.T),flush=True)
        if len(trail)>=3 or (len(trail)>=1 and len(op)>6):
            continue
        for k,o in reversed(list(enumerate(op))):
            h2,q2=extend(h,R,c,o)
            stack.append((h2,q2,trail+((k,o),)))
    print("summary",x,y,stats,"elapsed",round(time.monotonic()-t0,1),flush=True)
```

