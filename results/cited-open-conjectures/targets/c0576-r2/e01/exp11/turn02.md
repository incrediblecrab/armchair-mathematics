```python
from functools import reduce
from itertools import permutations
from math import gcd
import numpy as np
import time

# Compute extreme rays of the homogeneous necessary-test cone, without weight caps.
# Coordinates a,B,T,c,h,i,l; the eighth coordinate s later homogenizes 6Q.
def cone(q):
    eye = np.eye(7, dtype=int)
    a,B,T,c,h,i,l = eye
    n = (7,7*(q-2),(q-2)*(q-4))
    tests = [B-3*h-(q-2)*i, B-q*h-c, B-q*i-c,
             T-h-4*i-(q-4)*l, T-7*i-(q-6)*l,
             a-2*c-q*B, a-2*c-q*T, (q+1)*a-7*B-(q*q+q-6)*T,
             a-n[0]*h-n[1]*i-n[2]*l]
    for j,w in zip((3,1,0),(h,i,l)):
        tests.extend([T-q*w,a-2*c-q*q*w,a-j*B-(q+1-j)*T+q*w])
    rays = [(tuple(map(int,v)),127^(1<<k)) for k,v in enumerate(eye)]
    for bit,test in enumerate(tests,7):
        test = tuple(map(int,test))
        groups = [[],[],[]]
        for x,m in rays:
            v = sum(t*y for t,y in zip(test,x))
            groups[(v>0)-(v<0)+1].append((x,m,v))
        neg,zero,pos = groups
        new = [(x,m) for x,m,v in pos]+[(x,m|1<<bit) for x,m,v in zero]
        for x,m,v in pos:
            for y,p,w in neg:
                face = m&p
                if face.bit_count()<5: continue
                # A pair spans an edge of the section iff no third ray contains
                # its common active rows. Both endpoints already contain them.
                if sum((m0&face)==face for _,m0 in rays)!=2: continue
                z = tuple(v*b-w*a for a,b in zip(x,y))
                d = reduce(gcd,z)
                new.append((tuple(t//d for t in z),face|1<<bit))
        rays = new
    return [x for x,_ in rays]

def tensor(q):
    # C[x,y,z] is the polarization with C[x,x,x]=6*(6Q(x,s)).
    a,B,T,c,h,i,l,s = np.eye(8,dtype=object)
    terms = [(1,a-s,a-2*s,a-3*s)]
    for N,b in [(7*q,B),(q*(q*q+q-6),T),(1,2*c)]:
        terms.append((-N,b,b-s,b-2*s))
    for N,w,S in [(7*q*q,h,3*B+(q-2)*T),
                   (7*(q-2)*q*q,i,B+q*T),
                   ((q-2)*(q-4)*q*q,l,(q+1)*T),(3,c,q*B+2*c)]:
        terms.extend([(-3*N,w,w-s,a+(2*q-1)*s-S),(-2*q*N,w,w-s,w-2*s)])
    A = np.zeros((8,8,8),dtype=object)
    for k,*vs in terms:
        for x,y,z in permutations(vs):
            A += k*x[:,None,None]*y[None,:,None]*z[None,None,:]
    return A

def analyze(q):
    ts=time.monotonic()
    rays=cone(q)
    R=np.array([(*r,s) for r in rays for s in sorted({0,r[3]})],dtype=object)
    C=tensor(q)
    H=(R@C.reshape(8,64)).reshape(-1,8,8)
    diag=((R[:,None,:]@H)@R[:,:,None]).reshape(-1)
    print("q, rays before/after s lift, min diagonal, negative diagonals",
          q,len(rays),len(R),min(diag),sum(x<0 for x in diag),flush=True)
    if min(diag)<0:
        k=int(np.argmin(diag))
        print("negative diagonal ray",list(R[k]),"36Q_hom",diag[k],flush=True)

    # Certify the sign of each triple product by integer interval arithmetic.
    # A/(a) scales each ray positively, with natural units per coordinate.
    # Quantize to dyadic boxes; resolve any inconclusive product in full integers.
    scale=np.array([1,q,q,q,q*q,q*q,q*q,q],dtype=object)
    K=1<<23
    L=np.asarray((R*scale*K)//R[:,:1],dtype=np.int64)
    U=np.asarray(-((-R*scale*K)//R[:,:1]),dtype=np.int64)
    assert np.abs(U).max()<=K
    bad=tie=exact=0
    sample=None
    for j in range(len(R)):
        rows=R[j:]@H[j]
        v=rows*(q*q//scale)
        den=np.maximum(1,np.abs(v).max(axis=1)).reshape(-1,1)
        low=np.asarray(v*K//den,dtype=np.int64)
        vals=np.maximum(0,low)@L[j:].T+np.minimum(0,low)@U[j:].T
        for t,k in zip(*np.where(np.triu(vals<=0))):
            exact+=1
            g=rows[t]@R[j+k]
            if g<0:
                bad+=1
                if sample is None: sample=(R[j].tolist(),R[j+t].tolist(),R[j+k].tolist(),g)
            tie+=int(g==0)
    print("unordered triples, exact fallbacks, zeros, negatives, first negative",
          len(R)*(len(R)+1)*(len(R)+2)//6,exact,tie,bad,sample,
          "seconds",round(time.monotonic()-ts,2),flush=True)

for q in (8,16,32,64):
    analyze(q)
```
