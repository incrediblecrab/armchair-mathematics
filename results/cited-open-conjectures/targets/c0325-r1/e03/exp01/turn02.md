```python
from pathlib import Path
w=Path("/tmp/starcover-dfx2y8f3")
orient=r'''
from itertools import combinations, permutations
from collections import Counter
from pysat.solvers import Solver

def flats(obj):
    a,b,rc,rs,bc,bs=obj
    # Red indices 0..a-1, blue indices a..a+b-1, singleton a+b.
    n=a+b+1
    lines=[(1<<(n-1))|m for m in rc]+[(1<<(n-1))|(m<<a) for m in bc]
    lines += [m|(1<<(a+j)) for j,row in enumerate(rs) for m in row]
    lines += [(m<<a)|(1<<i) for i,row in enumerate(bs) for m in row]
    for i,j in combinations(range(n),2):
        m=(1<<i)|(1<<j)
        if not any(x&m==m for x in lines):
            lines.append(m)
    return n,lines

def hereditary(n,lines):
    # Check every restriction, excluding pencils (rank < 3).
    for deleted in range(n-2):
        for d in combinations(range(n),deleted):
            mask=((1<<n)-1)^sum(1<<i for i in d)
            ks=[(x&mask).bit_count() for x in lines]
            if max(ks)<n-deleted and sum(3-k for k in ks if k>=2)<3:
                return d
    return None

def orientations(n,lines,limit=1):
    chi={}
    eq=[]
    nvar=0
    pivots={}
    for t in combinations(range(n),3):
        m=sum(1<<i for i in t)
        v=0
        if not any(x&m==m for x in lines):
            nvar+=1
            v=nvar
            # Independent point reorientations flip precisely the triples
            # with odd intersection. Fix an independent set of triple signs.
            z=m
            while z:
                k=z.bit_length()-1
                if k not in pivots:
                    pivots[k]=z
                    eq.append([v])
                    break
                z^=pivots[k]
        i,j,k=t
        for perm in ((i,j,k),(j,k,i),(k,i,j)):
            chi[perm]=v
            chi[perm[0],perm[2],perm[1]]=-v
    aux=nvar
    prod={}
    def mul(x,y):
        nonlocal aux
        if not x or not y: return 0
        s=1 if (x>0)==(y>0) else -1
        a,b=sorted((abs(x),abs(y)))
        if (a,b) not in prod:
            aux+=1
            prod[a,b]=c=aux
            eq.extend([[-a,-b,c],[a,b,c],[a,-b,-c],[-a,b,-c]])
        return s*prod[a,b]
    for s in range(n):
        for a,b,c,d in combinations((i for i in range(n) if i!=s),4):
            q=[mul(chi[s,a,b],chi[s,c,d]),-mul(chi[s,a,c],chi[s,b,d]),mul(chi[s,a,d],chi[s,b,c])]
            q=[x for x in q if x]
            if q:
                eq.extend([q,[-x for x in q]])
    with Solver(name='g4',bootstrap_with=eq) as sol:
        num=0
        while sol.solve():
            model=sol.get_model()
            signs={t:0 if not v else (1 if v*model[abs(v)-1]>0 else -1) for t,v in chi.items()}
            yield signs
            num+=1
            if limit is not None and num>=limit:
                break
            sol.add_clause([-x for x in model[:nvar]])
'''
(w/"orient.py").write_text(orient)
import sys,json,time,signal
sys.path.insert(0,str(w))
from orient import *
from cover import enumerate_types
for i,obj in enumerate(json.loads((w/"small.json").read_text())):
    n,L=flats(obj)
    print("5,5",i,"bad deletion",hereditary(n,L),"orientation count",sum(1 for _ in orientations(n,L,None)),flush=True)
class Expired(Exception): pass
def stop(*unused): raise Expired
signal.signal(signal.SIGALRM,stop)
for a,b,seconds in [(5,6,75),(5,7,65),(6,6,100)]:
    path=w/f"types-{a}-{b}.jsonl"
    start=time.monotonic()
    count=0
    try:
        signal.alarm(seconds)
        with path.open('w') as f:
            def save(o,L):
                global count
                count+=1
                f.write(json.dumps(o)+"\n")
            stats=enumerate_types(a,b,save)
        print((a,b),"complete",stats,round(time.monotonic()-start,2),flush=True)
    except Expired:
        print((a,b),"partial",count,flush=True)
    finally:
        signal.alarm(0)
```
