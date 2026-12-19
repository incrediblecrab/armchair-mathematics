```python
from math import isqrt
import numpy as np

# Finite superset from turn 8. Enumerate also a, the number of clique
# vertices at the larger hub. Matchings can be on either or both sides.
bounds = [(2,25,25,4,2),(3,22,16,5,3),(4,28,16,7,4),
          (5,37,19,9,5),(6,47,20,12,6),(7,58,22,16,7),
          (8,71,6,1,5),(9,85,4,0,3),(10,100,3,0,2),
          (11,117,0,0,1),(12,134,0,0,0)]
D=1<<16
K=128
D2=D*D
wt=[isqrt(D2//max(1,d)) for d in range(16000)]
def rt(v):
    v=np.maximum(v,0)
    z=np.sqrt(v).astype(np.int64)
    z-=z*z>v
    z+=(z+1)*(z+1)<=v
    assert np.all((z*z<=v)&(v<(z+1)*(z+1)))
    return z
weights=np.array(wt)
target=16*D2//25

def test(X,Y,S,q,c,j,h,a):
    i=q-c
    x,y,s=(z.ravel() for z in np.indices((X+1,Y+1,S+1),dtype=np.int64))
    leaveA,leaveB=x-s-a,y-s-(c-a)
    ok=((x>=y)&(x>0)&(y+h>0)&(leaveA>=0)&(leaveB>=0)
        &(leaveA+leaveB>=2*i+j))
    x,y,s,leaveA,leaveB=(v[ok] for v in (x,y,s,leaveA,leaveB))
    if not len(x): return None
    # In each of two disjoint pools (clique, nonclique), put as many
    # higher-degree leaves as possible at the smaller hub to minimize R.
    jb=min(c-a,j); ja=j-jb
    tb=np.minimum(leaveB,2*i+j); ta=2*i+j-tb
    L=s*wt[2]+ja*wt[c+1]+(a-ja)*wt[c]+ta*wt[2]+(leaveA-ta)*D
    H=s*wt[2]+jb*wt[c+1]+(c-a-jb)*wt[c]+tb*wt[2]+(leaveB-tb)*D
    R=(L*weights[x+h]+H*weights[y+h])//D
    R+= (j*(j-1)//2*wt[(c+1)**2]+(c-j)*(c-j-1)//2*wt[c*c]
         +j*(c-j)*wt[c*(c+1)]+i*(D//2)+j*wt[2*(c+1)])
    if h: R+=weights[(x+1)*(y+1)]
    penalty=c*(c-1)+2*(i+j+h)
    trace=(3*(x+y)-s+2+penalty)*D2
    disc=rt(((x-y)**2+4*s*s)*D2)
    sig2=((x+y)*D2+D*disc)//2
    F=R*R+(s-2*(x+y)-penalty)*D2+D*disc
    minus=np.maximum.reduce([np.zeros_like(x),rt((x-a-i)*D2)-D,
                             rt(sig2-max(a,c-a)*D2)-2*D])
    plus=np.maximum(rt(sig2)+D,c*D)
    F=np.maximum(F,R*R+minus*minus+plus*plus-trace)
    for P,Q in ((1,0),(1,1),(0,1),(2,1),(1,2),(4,1),(1,4)):
        ok=F<=target
        x,y,s,R,trace,plus,minus,F=(v[ok] for v in (x,y,s,R,trace,plus,minus,F))
        if not len(x): return None
        # Compress to (P,Q) on hubs, uniform on clique, and B^t(P,Q)
        # on remaining leaves. Discarding all matching edges gives a
        # lower bound for lambda_1 by a nonnegative Rayleigh vector.
        den=P*P+Q*Q
        hnum=2*h*P*Q
        coupling=(a*P+(c-a)*Q)**2
        k=(x-a)*P*P+(y-c+a)*Q*Q+2*s*P*Q
        lo=np.full_like(x,(c-1)*K); hi=np.full_like(x,256*K)
        while np.any(hi-lo>1):
            t=(lo+hi)//2
            d=t-(c-1)*K
            v=(c*t*d*(den*t-hnum*K)
               -K*K*(coupling*t+c*k*d))
            lo,hi=np.where(v<0,t,lo),np.where(v<0,hi,t)
        plus=np.maximum(plus,D+lo*(D//K))

        # In the clique-deleted graph, only i leaf edges remain. On
        # the same hub and nonclique vectors the leaf diagonal is at
        # most 2*i*max(P,Q)^2/k. Opposite signs on the two supports
        # give a lower bound for -lambda_n.
        for sign in (1,-1):
            u=k if sign==1 else k-4*s*P*Q
            safe=np.maximum(1,u)
            hm=(sign*hnum*D+den-1)//den
            lm=(2*i*max(P,Q)**2*D+safe-1)//safe
            z=rt(u*D2//den)-(hm+lm+1)//2-D
            minus=np.maximum(minus,np.where(u>0,z,0))
        F=np.maximum(F,R*R+minus*minus+plus*plus-trace)
    ok=F<=target
    if not ok.any(): return None
    return np.stack((x[ok],y[ok],s[ok],F[ok]),axis=1)

for q,X,Y,S,J in bounds:
    cmin=q if q>=9 else 7 if q==8 else 3 if q==7 else 2
    n=0; ext=np.zeros(4,dtype=np.int64); cs=set(); worst=None
    for c in range(cmin,q+1):
        for j in range(min(c,J)+1):
            for h in range(2):
                for a in range(c+1):
                    v=test(X,Y,S,q,c,j,h,a)
                    if v is None: continue
                    cs.add(c); n+=len(v)
                    ext=np.maximum(ext,[*v[:,:3].max(axis=0),j])
                    row=v[v[:,3].argmin()]
                    rec=(int(row[3]),tuple(map(int,row[:3]))+(h,c,q-c,j,a))
                    if worst is None or rec<worst: worst=rec
    print("q, unscreened placements before pairing, c, max(x,y,s,j), worst:",
          q,n,sorted(cs),ext.tolist(),worst,flush=True)
```
