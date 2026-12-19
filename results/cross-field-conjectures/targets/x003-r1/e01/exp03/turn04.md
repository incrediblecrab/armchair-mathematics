```python
import itertools
from fractions import Fraction
from time import monotonic
import numpy as np

def equality_check():
    B = np.array([[2,6,-1], [2,3,4], [2,1,1]], dtype=np.int64)
    C = np.column_stack([np.cross(B[:,(i+1)%3], B[:,(i+2)%3]) for i in range(3)])
    D = 38
    assert np.array_equal(B.T @ C, D*np.eye(3,dtype=np.int64))
    def minimum(M,N,cap):
        bounds = cap*np.abs(N).max(axis=0)//D
        labels = np.array([z for z in itertools.product(*(range(-i,i+1) for i in bounds)) if any(z)])
        X = labels@M.T
        norms = np.abs(X).sum(axis=1)
        j = norms.argmin()
        assert norms[j] <= cap
        return int(norms[j]), bounds.tolist(), labels[j].tolist(), X[j].tolist()
    P,Q = minimum(B,C,6),minimum(C,B,19)
    print("equality case (m,h,s,t)=(1,2,1,1):",B.tolist(),C.tolist(),D,P,Q,Fraction(P[0]*Q[0],D),flush=True)

# Independent corner certificate. The primal vector Bz, the scalar r and
# the vector r*B^-T w are each affine in each normalized variable separately.
# Their values inside a box are convex combinations of their corner values
# with the SAME weights. Thus norm inequalities with affine RHS extend inside.
off = np.array(list(itertools.product(range(2),repeat=5)),dtype=np.int64)
pv = sorted([(u,v) for u,v in itertools.product(range(-2,3),repeat=2) if (u,v)>(0,0)],
            key=lambda z: sum(map(abs,z)))
dv = sorted(itertools.product(range(-1,6),range(-4,6)),
            key=lambda z: abs(z[0]-1)+abs(z[1]-1))

def check(box,H,num,den):
    K = H*H
    A,p,q,S,T = (box[:,None,:]+off[None,:,:]).transpose(2,0,1)
    R = A*(K-p*(H-q))                    # H^3 r
    active = (R.min(1)<2*H**3)&(R.max(1)>H**3)
    domain = int((~active).sum())
    box,A,p,q,S,T,R = (x[active] for x in (box,A,p,q,S,T,R))
    counts = [domain,0,0,0]
    if not len(box):
        return box,counts
    P = np.full(len(box),3*K,dtype=np.int64)
    for u,v in pv:
        z = H*(u*S+v*T)
        x,y = z+A*(H*u-p*v),z+A*(q*u+(H-p)*v)
        a,b,c = x[:,0],y[:,0],z[:,0]
        med = a+b+c-np.minimum(a,np.minimum(b,c))-np.maximum(a,np.maximum(b,c))
        k0 = (-med//K)*K
        for k in (k0[:,None],k0[:,None]+K):
            P = np.minimum(P,(np.abs(x+k)+np.abs(y+k)+np.abs(z+k)).max(1))
    # The transverse dual witness (0,1,0) has norm 2/r.
    active = 2*den*H*P > num*np.maximum(H**3,R.min(1))
    counts[1] = int((~active).sum())
    box,p,q,S,T,R,P = (x[active] for x in (box,p,q,S,T,R,P))
    for u,v in dv:
        if not len(box):
            break
        X,Y = H*u-S,H*v-T
        x,y = H*((H-p)*X-q*Y),H*(p*X+H*Y)
        z = R-x-y
        triangle = ((x>=0)&(y>=0)&(z>=0)).all(1)
        small = (den*P[:,None]*(np.abs(x)+np.abs(y)+np.abs(z)) <= num*K*R).all(1)
        counts[2] += int(triangle.sum())
        counts[3] += int((small&~triangle).sum())
        active = ~(triangle|small)
        if not active.all():
            box,p,q,S,T,R,P = (x[active] for x in (box,p,q,S,T,R,P))
    return box,counts

equality_check()
num,den = 45,16
parents = np.array([[1,0,0,0,0],[2,0,0,0,0]],dtype=np.int64)
start = monotonic()
for d in range(11):
    H = 1<<d
    keep = []
    counts = np.zeros(4,dtype=np.int64)
    seen = 0
    complete = True
    for j in range(0,len(parents),16):
        group = parents[j:j+16]
        boxes = group if d==0 else (2*group[:,None,:]+off[None,:,:]).reshape(-1,5)
        U,cc = check(boxes,H,num,den)
        counts += cc
        seen += len(boxes)
        if len(U):
            keep.append(U)
        if monotonic()-start>210 and j+16<len(parents):
            complete = False
            break
    parents = np.concatenate(keep) if keep else np.empty((0,5),dtype=np.int64)
    assert seen == int(counts.sum())+len(parents)
    print("depth, visited, excluded(domain/transverse/triangle/other), remaining, complete, seconds:",
          d,seen,counts.tolist(),len(parents),complete,int(monotonic()-start),flush=True)
    if complete and not len(parents):
        print("CERTIFIED: every admissible real parameter is triangle-covered",
              "or has systole product at most",Fraction(num,den),flush=True)
        break
    if not complete or monotonic()-start>210 or len(parents)>160000:
        break
```
