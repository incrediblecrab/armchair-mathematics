```python
from pathlib import Path
import sys, time
work = Path("/tmp/macdonald_4x5_a47nv2sp")
sys.path.insert(0,str(work))
from core import *

plan = r'''
from core import *

@cache
def wexp(a,p,k):
    z=Counter(hook_exp(a,k))
    z.subtract(hook_exp(p,k))
    z[1]-=sum(a)-sum(p)
    z.update(dict(psi_exp(a,p,k)))
    return tuple(sorted((e,c) for e,c in z.items() if c))

@cache
def operands(a,m):
    b,s=m[:-1],m[-1]
    return (tuple(p for p in down(a,s,len(b)) if dom(p,b)),
            tuple(v for v in up(b,s) if v!=m and dom(a,v)))

def grid(n):
    return [(a,m) for a in parts(n,4,n) if len(a)==4
            for m in parts(n,5,n) if len(m)==5 and dom(a,m)]

def nodes(targets):
    seen=set()
    out=[]
    def visit(a,m):
        key=(a,m)
        if key in seen: return
        seen.add(key)
        if a!=m:
            b=m[:-1]
            ps,vs=operands(a,m)
            for p in ps: visit(p,b)
            for v in vs: visit(a,v)
        out.append(key)
    for a,m in targets: visit(a,m)
    return out

@cache
def degree(a,m,k):
    return k*sum(v*(v-1)//2 for v in a)+sum(i*v for i,v in enumerate(m))

def stats(n,k):
    from collections import defaultdict
    targets=grid(n)
    tasks=nodes(targets)
    f=h=dn=dl=single=common=0
    bylen=Counter()
    for a,m in tasks:
        bylen[len(m)]+=1
        if a==m: continue
        ps,vs=operands(a,m)
        f+=len(ps); h+=len(vs)
        den={}
        for p in ps:
            w=wexp(a,p,k)
            for e,c in w:
                if c<0: den[e]=max(den.get(e,0),-c)
            single+=sum(abs(c) for _,c in w)*(1+degree(a,m,k))
        l=sum(den.values())
        dn=max(dn,l)
        dl=max(dl,sum(e*c for e,c in den.items()))
        common+=(len(ps)+2)*l*(1+degree(a,m,k))
    print("plan",n,k,"nodes by target length",sorted(bylen.items()),
          "Macdonald/HL terms",f,h,"max common binomial factors/degree",dn,dl,
          "individual/common factor-coefficient work",single,common,flush=True)
'''
(work/"plan.py").write_text(plan)
from plan import *
start=time.monotonic()
for n,k in [(16,3),(24,5),(27,9)]:
    stats(n,k)
print("elapsed",round(time.monotonic()-start,2))
```
