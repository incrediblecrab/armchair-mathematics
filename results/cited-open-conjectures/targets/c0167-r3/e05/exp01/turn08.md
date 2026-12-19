```python
from math import isqrt
from collections import Counter
import numpy as np

# Refine to individual (x,y,s,h,c,i,j) without assuming a placement.
# For fixed counts the worst hub-incidence weight is exact by rearrangement:
# assign the private leaves of highest degree to the smaller hub first.
D = 1 << 15
D2 = D*D
target = 16*D2//25
wt = np.array([isqrt(D2//max(1,d)) for d in range(3002)], dtype=np.int64)
alpha = D-int(wt[2])

def rt(v):
    v=np.maximum(v,0)
    t=np.sqrt(v).astype(np.int64)
    t=t-(t*t>v)
    t=t+((t+1)*(t+1)<=v)
    assert np.all(t*t<=v) and np.all(v<(t+1)*(t+1))
    return t

# Coordinate maxima from turns 6 and 7 (intersect the two supersets).
limits=[
    (2,1996,402,55),(3,605,180,42),(4,341,138,38),
    (5,247,127,35),(6,183,93,32),(7,171,74,35),
    (8,183,87,42),(9,194,87,42),(10,200,87,45),
    (11,212,87,48),(12,218,74,51),(13,230,77,58),
    (14,247,74,67),(15,271,68,51),(16,300,22,12),
    (17,318,19,6),(18,341,19,3),(19,370,16,3),
    (20,393,9,3),(21,417,6,3),(22,446,3,3),(23,481,3,3)]
cspecial={13:range(4,14),14:range(5,15),15:range(6,16),16:range(7,17),
          17:[8,9,14,15,16,17],18:[8,9,16,17,18],19:[17,18,19],
          20:[19,20],21:[20,21],22:[22],23:[23]}
jmax={16:12,17:11,18:9,19:7,20:8,21:5,22:2,23:2}

def sweep(X,Y,S,q,c,h):
    i=q-c
    lc,lf=D-int(wt[c]),D-int(wt[c+1])
    clique=[]
    for j in range(c+1):
        u=c-j
        clique.append((j*(j-1)//2)*wt[(c+1)**2]+(u*(u-1)//2)*wt[c*c]+j*u*wt[c*(c+1)])
    clique=np.array(clique)
    ext=np.zeros(4,dtype=np.int64)
    total=0
    worst=None
    for start in range(1,X+1,128):
        x,y=np.broadcast_arrays(np.arange(start,min(start+128,X+1),dtype=np.int64)[:,None],
                                np.arange(1-h,Y+1,dtype=np.int64)[None,:])
        ok=(x>=y)&(x+y>=c+2*i)
        stack=[(x[ok],y[ok],0,S,0,min(c,jmax.get(q,c)))]
        while stack:
            x,y,sl,sh,jl,jh=stack.pop()
            ok=(y>=sl)&(x+y>=2*sl+c+2*i+jl)
            x,y=x[ok],y[ok]
            if not len(x): continue
            su=np.minimum(np.minimum(sh,y),(x+y-c-2*i-jl)//2)
            ju=np.minimum(jh,x+y-c-2*i-2*sl)
            A,B=wt[x+h],wt[y+h]
            loss=c*lc+ju*(lf-lc)+(2*i+ju)*alpha
            slots=y-sl
            f=np.minimum(slots,ju)
            g=np.minimum(slots-f,c-ju)
            t=np.minimum(slots-f-g,2*i+ju)
            smallloss=f*lf+g*lc+t*alpha
            hub=(A*((x+y)*D-2*su*alpha-loss)
                 +(B-A)*(y*D-su*alpha-smallloss))//D
            R=hub+clique[ju]+i*(D//2)+jl*wt[2*(c+1)]
            if h: R+=rt(D2//((x+1)*(y+1)))
            R=np.maximum(R,0)
            disc=rt(((x-y)**2+4*sl**2)*D2)
            sig2=((x+y)*D2+disc*D)//2
            penalty=c*(c-1)+2*(i+ju+h)
            F1=R*R+(sl-2*(x+y)-penalty)*D2+disc*D
            # Lower bound -lambda_n via the induced star after removing
            # clique leaves and one endpoint of each remaining internal match.
            # Alternatively use the signed star test on all remaining neighbors
            # of the large hub: -lambda_n >= sqrt(k)-i/k, k >= x-c.
            k=np.maximum(1,x-c)
            minus=np.maximum.reduce([
                np.zeros_like(x),rt((x-c-i)*D2)-D,
                np.where(x>c,rt(k*D2)-(i*D+k-1)//k-D,0),
                rt(sig2-c*D2)-2*D])
            # Compress to the uniform clique and uniform hub pair, or
            # the clique and the large hub (>=c-y+sl clique neighbors).
            z=(c-1-h)**2+2*c
            pe=D+((c-1+h)*D+isqrt(z*D2))//2
            bigc=np.maximum(0,c-y+sl)
            pb=D+((c-1)*D+rt((c-1)**2*D2+4*bigc**2*D2//c))//2
            plus=np.maximum(np.maximum(rt(sig2)+D,pb),pe)
            trace=(3*(x+y)-sl+2+penalty)*D2
            F2=R*R+minus*minus+plus*plus-trace
            low=np.maximum(F1,F2)
            keep=low<=target
            x,y,low=x[keep],y[keep],low[keep]
            if not len(x): continue
            if sl<sh or jl<jh:
                if sh-sl>=jh-jl:
                    m=(sl+sh)//2
                    stack.extend([(x,y,sl,m,jl,jh),(x,y,m+1,sh,jl,jh)])
                else:
                    m=(jl+jh)//2
                    stack.extend([(x,y,sl,sh,jl,m),(x,y,sl,sh,m+1,jh)])
            else:
                total+=len(x)
                ext=np.maximum(ext,[x.max(),y.max(),sl,jl])
                a=low.argmin()
                rec=(int(low[a]),(int(x[a]),int(y[a]),sl,h,c,i,jl))
                if worst is None or rec<worst: worst=rec
    return total,ext,worst

for q,X,Y,S in limits:
    total=0; ext=np.zeros(4,dtype=np.int64); cs=[]; worst=None
    for c in cspecial.get(q,range(2,q+1)):
        for h in range(2):
            n,e,w=sweep(X,Y,S,q,c,h)
            if n:
                cs.append(c); total+=n; ext=np.maximum(ext,e)
                if worst is None or w<worst: worst=w
    print("q, unscreened profiles, c, max(x,y,s,j), worst lower bound numerator and profile:",
          q,total,sorted(set(cs)),ext.tolist(),worst,flush=True)
```
