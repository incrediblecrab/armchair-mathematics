```python
from pathlib import Path
import sys
work=Path('/tmp/ktt_hive8_x2_1uezj')
sys.path.insert(0,str(work))
from grid import *
from math import gcd

def allpat(n):
    g=Grid(n)
    pre=defaultdict(list)
    for a in g.maskrange:
        for b in g.maskrange:
            if b<a: continue
            for c in range(a,1<<(n-1)):
                if (a,b,c)!=g.canonical(a,b,c): continue
                cod=g.cod[a]+g.cod[b]+g.cod[c]
                if cod<len(g.intP)-3: continue
                ds=g.disp((a,b,c))
                if max(ds)==3:
                    pre[cod].append((a,b,c))
    return g,pre

def both(g,p):
    return min(g.canonical(*p),g.canonical(*(g.rev[t] for t in p)))
def detstat(g,p):
    rs=normals(g,g.disp(p))
    forms=tuple(sorted({max(a,tuple(-v for v in a)) for a in rs if any(a)}))
    return maxdet(forms),len(forms),sum(any(a) for a in rs)
for n in (7,8):
    g,pre=allpat(n)
    print("rank",n,"all flat-displacement dimension 3 by codimension:",
          sorted((c,len(v)) for c,v in pre.items()))
    ps=set(pre[len(g.intP)-3])
    cand={}
    for p in ps:
        key=both(g,p)
        det,k,r=detstat(g,p)
        if key not in cand or (det,k,r,p)<cand[key]:
            cand[key]=(det,k,r,p)
    print("nominal dimension 3, best of two hive orientations per LR symmetry class:",
          sorted(Counter(v[0] for v in cand.values()).items()))
    print("nominal dimension 3 missing dual layout:",sum(g.canonical(*(g.rev[t] for t in p)) not in ps for p in ps))
    if n==8:
        chosen=[v[-1] for v in sorted(cand.values()) if v[0]>1]
        (work/'chosen.json').write_text(json.dumps(chosen))
        (work/'allflat3.json').write_text(json.dumps({c:v for c,v in pre.items()}))
        print("chosen",len(chosen),"row counts",sorted(Counter(detstat(g,p)[2] for p in chosen).items()))
        print("first pattern and nonconstant rows:",chosen[0])
        rs=normals(g,g.disp(chosen[0]))
        print([(i,a) for i,a in enumerate(rs) if any(a)])
```

