```python
from pathlib import Path
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
work=Path("/tmp/lr4glue-milwxide")
exec((work/"glue.py").read_text())
for d in range(6,10):
    if screen(d,"both"): break

projection = r'''
import math
from itertools import combinations, product
from functools import reduce

def primitive(v):
    v=tuple(map(int,v))
    g=reduce(math.gcd,v,0)
    return tuple(x//g for x in v) if g else v

@lru_cache(None)
def system(right):
    # Coordinates: three internal tableau parameters, three shared label
    # parameters, four row lengths, three overlaps, rectangular width.
    I=np.eye(14,dtype=np.int64)
    x,y,z=I[:3]; a,b,c=I[3:6]; r=I[6:10]; o=I[10:13]; d=I[13]
    O=0*x; n=sum(r)
    if right: a,b,c=n-3*d+a+b+c,d-c,d-b
    S=np.array([[O,O,O,O],[r[0],O,O,O],
                [x,sum(r[:2])-x,O,O],
                [y,z,sum(r[:3])-y-z,O],
                [a,b,c,n-a-b-c]])
    V=S[1:]-S[:-1]
    eq=[*V.reshape(-1,14),*(S[:-1,:3]-S[1:,1:]).reshape(-1,14),d-a]
    for i in range(3):
        for j in range(4):
            eq.append(r[i+1]-o[i]+V[i,:j].sum(0)-V[i+1,:j+1].sum(0))
    return np.array(sorted({primitive(v) for v in eq if np.any(v)}))

def dependencies(T):
    # Positive circuits of at most four distinct nonzero normals in R^3.
    T=np.asarray(T,dtype=np.int64)
    for k in (2,3,4):
        for ix in combinations(range(len(T)),k):
            A=T[list(ix)].T
            for rows in combinations(range(3),k-1):
                M=A[list(rows)]
                if k==2: u=np.array([M[0,1],-M[0,0]])
                elif k==3: u=np.cross(*M)
                else:
                    u=np.array([(-1)**i * (M[0,js]@np.cross(M[1,js],M[2,js]))
                                for i in range(4) for js in [[j for j in range(4) if j!=i]]])
                if np.any(u): break
            if (np.all(u>0) or np.all(u<0)) and not np.any(A@u):
                yield ix,primitive(abs(u))

@lru_cache(None)
def project(right):
    E=system(right)
    T=sorted(set(primitive(e[:3]) for e in E if np.any(e[:3])))
    Z={}
    def insert(q,mask):
        q=primitive(q)
        Z[q]=Z.get(q,0)|mask
    for e in E:
        if not np.any(e[:3]): insert(e[3:],0)
    group=[[e for e in E if primitive(e[:3])==t] for t in T]
    for ix,u in dependencies(T):
        for rows in product(*(group[i] for i in ix)):
            gs=[reduce(math.gcd,map(int,e[:3])) for e in rows]
            den=math.lcm(*gs)
            q=sum(e[3:]*(v*den//g) for e,v,g in zip(rows,u,gs))
            insert(q,sum(1<<i for i in ix))
    K=np.array(list(Z),dtype=np.int64)
    return T,K,np.array(list(Z.values()),dtype=np.int64)

def pars(sh,d):
    return np.array([b[0]+b[1]+(d,) for b in sh],dtype=np.int64)
'''
(work/"proj.py").write_text(projection)
exec(projection)
# Farkas elimination projects the block onto its label. A tight projected
# circuit also certifies equality for every internal normal in its support.
for right in (False,True):
    T,K,masks=project(right)
    dirs=sorted(set(primitive(q[:3]) for q in K))
    print("right, tableau inequalities, internal directions, projected forms, projected directions:",
          right,len(system(right)),len(T),len(K),len(dirs),flush=True)
    print("directions",dirs,flush=True)
    for d in (6,9):
        n=2*d-1
        sh=blocks(4*d-n if right else n,d,"both")[::23]
        pp=pars(sh,d)
        for m in (1,2):
            lab=np.array(parts(m*n,m*d),dtype=np.int64)[:,:3]
            v=profiles(sh,d,m)
            if right: v=v[:,align(n,d,m)]
            constants=m*pp@K[:,3:].T
            variable=lab@K[:,:3].T
            for j in range(0,len(sh),32):
                pred=np.all(constants[j:j+32,None,:]+variable[None,:,:]>=0,axis=2)
                assert np.array_equal(pred,v[j:j+32]>0)
        print("support agrees at scales 1 and 2 for",len(sh),"blocks, d =",d,flush=True)
```
