```python
import itertools
from time import monotonic
import numpy as np

# Cover real parameters, with h normalized to 1. Coordinates:
# A=a/h, p=b/a, q=c/a, S=s/h, T=t/h; r=J/(ha)=A*(1-p+p*q).
# All interval endpoints are integers in units 1/L. Norm bounds use 1/L^2.
L = 8192
K = L*L
offsets = np.array(list(itertools.product((0,1), repeat=5)), dtype=np.int64)
primal = [(1,0),(0,1),(1,1),(1,-1)] + [
    (u,v) for u,v in itertools.product(range(-2,3), repeat=2)
    if (u,v)>(0,0) and max(abs(u),abs(v))==2]
dual = sorted(itertools.product(range(-1,6),range(-4,6)),
              key=lambda uv: (abs(uv[0]-1)+abs(uv[1]-1),uv))
stats = [0,0,0,0]

def mul(lo,hi,x,y):
    # [lo,hi] nonnegative; [x,y] arbitrary.
    return np.minimum(lo*x,hi*x),np.maximum(lo*y,hi*y)

def unresolved(box,w):
    A,p,q,S,T = box.T
    r0 = A*(K-(p+w)*(L-q))//L
    r1 = -(-((A+w)*(K-p*(L-q-w)))//L)
    ok = (r0<2*K)&(r1>K)
    stats[0] += int((~ok).sum())
    if not ok.any():
        return box[:0]
    box = box[ok]
    A,p,q,S,T = box.T
    r0 = np.maximum(K,r0[ok])
    P = np.full(len(box),3*K,dtype=np.int64)
    for u,v in primal:
        f = (u*S+v*T)*L
        fl,fh = f+(min(0,u)+min(0,v))*w*L,f+(max(0,u)+max(0,v))*w*L
        x,y = u*L-v*p,u*q+v*(L-p)
        xl,xh = mul(A,A+w,x+min(0,-v)*w,x+max(0,-v)*w)
        yl,yh = mul(A,A+w,y+(min(0,u)+min(0,-v))*w,y+(max(0,u)+max(0,-v))*w)
        xl,xh,yl,yh = xl+fl,xh+fh,yl+fl,yh+fh
        mx,my,mz = xl+xh,yl+yh,fl+fh
        median = mx+my+mz-np.minimum(mx,np.minimum(my,mz))-np.maximum(mx,np.maximum(my,mz))
        k0 = (-median//(2*K))*K
        for k in (k0,k0+K):
            norm = np.maximum(-xl-k,xh+k)+np.maximum(-yl-k,yh+k)+np.maximum(-fl-k,fh+k)
            P = np.minimum(P,norm)
    # Transverse dual label (0,1,0) has norm 2/r throughout.
    ok = 2*P>3*r0
    stats[1] += int((~ok).sum())
    box,P,r0 = box[ok],P[ok],r0[ok]
    for u,v in dual:
        if not len(box):
            break
        A,p,q,S,T = box.T
        X,Y = u*L-S,v*L-T
        xl,xh = mul(L-p-w,L-p,X-w,X)
        bl,bh = mul(q,q+w,Y-w,Y)
        xl,xh = xl-bh,xh-bl
        yl,yh = mul(p,p+w,X-w,X)
        yl,yh = yl+(Y-w)*L,yh+Y*L
        kl,kh = mul(L-q-w,L-q,Y-w,Y)
        kl,kh = kl+(X-w)*L,kh+X*L
        # r*phi=(x,y,r-k), k=x+y, for dual label (1,u,v).
        # Its l1 norm is r+2*max(0,-x,-y,k-r,x-r,y-r,-k).
        e = np.maximum(0,np.maximum.reduce([-xl,-yl,kh-r0,xh-r0,yh-r0,-kl]))
        ok = P*(r0+2*e)>3*K*r0
        stats[2] += int((e==0).sum())
        stats[3] += int(((~ok)&(e!=0)).sum())
        if not np.all(ok):
            box,P,r0 = box[ok],P[ok],r0[ok]
    return box

boxes = np.array([[L,0,0,0,0],[2*L,0,0,0,0]],dtype=np.int64)
w = L
start = monotonic()
for d in range(14):
    keep = []
    examined = 0
    complete = True
    for j in range(0,len(boxes),256):
        parents = boxes[j:j+256]
        blocks = parents if d==0 else (parents[:,None,:]+w*offsets[None,:,:]).reshape(-1,5)
        U = unresolved(blocks,w)
        if len(U):
            keep.append(U)
        examined += len(blocks)
        if monotonic()-start>215:
            complete = j+256>=len(boxes)
            break
    boxes = np.concatenate(keep) if keep else np.empty((0,5),dtype=np.int64)
    print("depth,side,examined,remaining,complete layer,cumulative exclusions"
          " (domain, transverse, triangle, other dual),seconds:",
          d,f"{w}/{L}",examined,len(boxes),complete,stats,int(monotonic()-start),flush=True)
    if not len(boxes) and complete:
        print("CERTIFIED: all real admissible body-diagonal parameters satisfy product <= 3.")
        break
    if not complete or monotonic()-start>215 or w==1 or len(boxes)>300000:
        print("sample unresolved lower corners (A,p,q,S,T), denominator",L,
              boxes[::max(1,len(boxes)//10)][:10].tolist(),flush=True)
        break
    w //= 2
```
