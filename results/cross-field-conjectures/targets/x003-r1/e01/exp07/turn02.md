```python
import itertools
from fractions import Fraction as F
import numpy as np

# Cover continuous parameter boxes, not just their grid points.
# Each row is the lower corner (S,H,U,V)/N; widths are fixed integers/N.
p, q = (-5,3,2), (-2,5,-3)
c, d = (-8,1,7), (1,7,-8)

def bound(rows, N, ds):
    S,H,U,V = rows.T
    dh,du,dv = 3,1,1
    # A/(3*N*H) bounds lambda/h from above.
    denA = 3*N*H
    A = 10*3*N*N + np.zeros_like(H)
    for k in range(7):
        i0 = (N-k*(2*U+du))//(2*N)
        j0 = (N-k*(2*V+dv))//(2*N)
        for di,dj in itertools.product((0,-1,1), repeat=2):
            if k==0 and (di,dj) not in ((1,0),(0,1),(-1,1),(1,1)):
                continue
            I = (i0+di)*N+k*U
            J = (j0+dj)*N+k*V
            high,low = np.zeros_like(H),np.zeros_like(H)
            for x,y in zip(p,q):
                Q0 = y*N+x*S
                Qlo,Qhi = Q0+min(0,x*ds),Q0+max(0,x*ds)
                # First bound Q*(J+[0,k*dv]), then add x*(I+[0,k*du])*N.
                f0 = x*I*N
                fhi = (f0+max(0,x*k*du)*N
                       +np.maximum(Qlo*J,Qhi*J)+np.maximum(Qhi,0)*k*dv)
                flo = (f0+min(0,x*k*du)*N
                       +np.minimum(Qlo*J,Qhi*J)+np.minimum(Qlo,0)*k*dv)
                high=np.maximum(high,fhi)
                low=np.minimum(low,flo)
            A=np.minimum(A,np.maximum(k*denA,np.maximum(6*high-k*N*H,k*N*H-6*low)))

    # B/(57*N^2) bounds h*lambda(dual) from above.
    denB=57*N*N
    B=np.full_like(H,3*denB)
    for a in range(6):
        for b in range(1 if a==0 else -5,6):
            wlo,whi=[],[]
            for x,y in zip(c,d):
                f = (a*x+b*y)*N-a*y*S
                lo,hi=f+min(0,-a*y*ds),f+max(0,-a*y*ds)
                wlo.append(lo*H+np.minimum(lo,0)*dh)
                whi.append(hi*H+np.maximum(hi,0)*dh)
            low=np.minimum.reduce(wlo)
            high=np.maximum.reduce(whi)
            # Use two candidate j's around a median; choosing fewer witnesses
            # can weaken an upper bound but cannot falsely exclude a box.
            med2=np.sort(np.array(wlo)+np.array(whi),axis=0)[1]
            phase=a*U+b*V
            j0=(57*N*(2*phase+a*du+b*dv)-med2)//(2*denB)
            for j in (j0,j0+1):
                z=(j*N-phase)*57*N
                zlo=z-(a*du+max(b*dv,0))*57*N
                zhi=z-min(b*dv,0)*57*N
                C=np.maximum(np.maximum(3*zhi,-3*zlo),np.maximum(2*high-zlo,zhi-2*low))
                B=np.minimum(B,C)
    return A*B, denA*denB

def cover(name, ds, last, limit):
    rows=np.array(list(itertools.product(range(-6,6,ds) if ds else [0],
                  range(12,48 if ds else 120,3),range(-6,6),range(-6,6))),dtype=np.int64)
    offsets=np.array(list(itertools.product((0,ds) if ds else (0,), (0,3),(0,1),(0,1))))
    for level in range(last+1):
        N=12*2**level
        assert N<=1536
        gaps=[]; rem=[]; best=F(0); loc=None
        for start in range(0,len(rows),4096):
            r=rows[start:start+4096]
            num,den=bound(r,N,ds)
            mask=num>3*den
            if mask.any():
                rem.append(r[mask])
                gaps.append((num[mask],den[mask]))
                ix=np.argmax(num/den)
                val=F(int(num[ix]),int(den[ix]))
                if val>best:
                    best,loc=val,r[ix].tolist()
        n=sum(map(len,rem))
        print(name,"level",level,"N",N,"checked",len(rows),"unresolved",n,
              "largest witness upper bound",str(best),"at",loc,flush=True)
        if not n:
            break
        r=np.concatenate(rem)
        if level==last or n*len(offsets)>limit:
            lo,hi=r.min(axis=0),r.max(axis=0)+[ds,3,1,1]
            print("remaining hull (S,H,U,V) numerator bounds:",lo.tolist(),hi.tolist(),"over",N)
            print("remaining original height slabs:",
                  dict(zip(*[x.tolist() for x in np.unique((r[:,1]*4)//N,return_counts=True)])))
            print("sample unresolved lower corners:",r[::max(1,n//8)][:8].tolist(),flush=True)
            break
        rows=(2*r[:,None,:]+offsets).reshape(-1,4)

cover("zero",0,7,160000)
cover("sheared",2,6,200000)
```
