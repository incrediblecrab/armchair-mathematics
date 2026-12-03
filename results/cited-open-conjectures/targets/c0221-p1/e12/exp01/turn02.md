```python
from pathlib import Path
import sys
root = next(Path(".").glob("s5lift_*/blocks.py")).parent
sys.path.insert(0,str(root))
(root/"certify.py").write_text(r'''
from blocks import *
from math import gcd
from functools import reduce
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
from time import monotonic
from pathlib import Path
import json

root=Path(__file__).parent
records=root/"certificates.jsonl"

def primitive(v):
    g=reduce(gcd,(int(x) for x in v),0)
    return v if g<=1 else v//g

def certify(A,C):
    R,P,det=pivots(A)
    r=len(P); N=A.shape[1]; h=N-r
    out=dict(shape=list(A.shape),rank=r,minor=det,closure=0)
    if not h: return out
    F=[j for j in range(N) if j not in P]
    if r:
        D=DomainMatrix.from_list(A[np.ix_(R,P)].tolist(),ZZ)
        J,den=D.inv_den()
        J=np.array(J.to_Matrix().tolist(),dtype=object); den=int(den)
    else:
        J=np.empty((0,0),dtype=object); den=1
    AA=A.astype(object); CC=C.astype(object)
    V=np.zeros((N,h),dtype=object)
    V[F,:]=den*np.eye(h,dtype=object)
    if r: V[P,:]=-J@AA[np.ix_(R,F)]
    assert not np.any(AA@V), ("modular rank is not classical rank",out)
    basis={}
    queue=[]
    def add(v):
        v=primitive(v)
        for i in sorted(basis):
            if v[i]:
                u=basis[i]; g=gcd(v[i],u[i])
                v=primitive((u[i]//g)*v-(v[i]//g)*u)
        nz=np.flatnonzero(v)
        if len(nz):
            basis[int(nz[0])]=v
            queue.append(v)
    for v in V.T: add(v.copy())
    assert len(queue)==h
    for v in queue:
        Cv=CC@v
        w=np.zeros(N,dtype=object)
        if r: w[P]=-J@Cv[R]
        residual=AA@w+den*Cv
        if np.any(residual):
            out['failure']='nonzero Krylov residual'
            for t in (1,2,3,5,11,101):
                S,Q,dt=pivots(A+t*C)
                if len(Q)>r:
                    S=S[:r+1]; Q=Q[:r+1]
                    _,_,z=pivots((A+t*C)[np.ix_(S,Q)])
                    out.update(q=t,rows=S,cols=Q,jumpminor=z)
                    break
            return out
        add(w)
    out['closure']=len(queue)
    return out

def clear():
    source.cache_clear(); transition.cache_clear(); straight.cache_clear()
    tabs.cache_clear()

def run(plan,seconds=235):
    done={ (tuple(o['lam']),tuple(o['beta'])) for line in
          (records.read_text().splitlines() if records.exists() else [])
          for o in [json.loads(line)] if 'failure' not in o }
    start=monotonic(); last=None; count=0
    for lam,beta in plan:
        if (lam,beta) in done: continue
        if monotonic()-start>seconds: break
        if last!=lam: clear(); last=lam
        A,C=pencil(lam,beta)
        o=certify(A,C); o.update(lam=lam,beta=beta)
        with records.open('a') as f: f.write(json.dumps(o)+'\n')
        if 'failure' in o:
            print("INVESTIGATE",o,flush=True); break
        done.add((lam,beta)); count+=1
    print("new blocks",count,"seconds",round(monotonic()-start,2),flush=True)

def summary():
    data={(tuple(o['lam']),tuple(o['beta'])):o for line in records.read_text().splitlines()
          for o in [json.loads(line)]}
    for n in sorted({sum(l) for l,b in data}):
        rows=[o for (l,b),o in data.items() if sum(l)==n and 'failure' not in o]
        live=[o for o in rows if o['shape'][1]>o['rank']]
        print("degree,certified/expected,nonzero,sum multiplicities,max closure:",
              n,f"{len(rows)}/{7*len(list(parts(n)))}",len(live),
              sum(o['shape'][1]-o['rank'] for o in live),max([o['closure'] for o in live]+[0]))
    for n,b in [(6,(2,2,1)),(7,(2,1,1,1))]:
        print("priority",n,b,[(l,o['rank'],o['shape'][1],o['minor'],o['closure'])
              for (l,bb),o in data.items() if sum(l)==n and bb==b and o['shape'][1]>o['rank']])
''')
from certify import *
priority=[(l,b) for n,b in [(6,(2,2,1)),(7,(2,1,1,1))] for l in parts(n)]
plan=[(l,b) for n in range(9) for l in parts(n) for b in parts(5)]
run(priority+plan)
summary()
```
