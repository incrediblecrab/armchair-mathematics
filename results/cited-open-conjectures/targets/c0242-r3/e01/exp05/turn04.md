```python
import math
import time
from functools import lru_cache
import numpy as np

# x=m-d0, y=m+d0+1, offsets (0,p,q,r,h).
# B_j/B_0 <= (x/y)^j. A zero constant moment requires x/y>1/2,
# hence 3x>x+y>=8195 and x>=2732. Cover the entire unbounded
# search in the compact coordinates t=x/y, v=2732/x.
C, K, Q, D = 2732, 1 << 44, 1 << 49, 80
den = C*K*K
start = time.monotonic()
stats = dict(boxes=0, integer_checks=0, unresolved=0)
unresolved = set()
hits = []

def ceildiv(a,b):
    return -(-a//b)

@lru_cache(maxsize=6000)
def bounds(t0,t1,v0,v1,H):
    # t and v endpoints have denominator K. Every enclosure is outward
    # rounded. R_{j+1}/R_j=t(1-jv/C)/(1+jt v/C) increases in t
    # and decreases in v. W_j=j(1-t+(j-1)tv/C) does the opposite in t.
    l = u = Q
    lows, ups, gl, gu = [l], [u], [0], [0]
    for i in range(H):
        l = l*t0*(C*K-i*v1)//(den+i*t0*v1)
        u = ceildiv(u*t1*(C*K-i*v0),den+i*t1*v0)
        j = i+1
        wl = j*((K-t1)*K*C + i*t1*v0)
        wu = j*((K-t0)*K*C + i*t0*v1)
        lows.append(l); ups.append(u)
        gl.append(l*wl//den); gu.append(ceildiv(u*wu,den))
    return tuple(np.array(z,dtype=np.int64) for z in (lows,ups,gl,gu))

@lru_cache(maxsize=1000)
def exactrow(x,y,H):
    row = [math.prod(range(y,y+H))]
    for j in range(H):
        b,rem = divmod(row[-1]*(x-j),y+j)
        assert not rem
        row.append(b)
    return row

def exactbox(A,t0,t1,v0,v1,H):
    if not v0:
        return False
    xl,xh = max(H,ceildiv(C*K,v1)), C*K//v0
    if xl>xh:
        return True
    if xh-xl>12 or (1+xh-xl)*(3+xh*K*(t1-t0)//(t1*t0))*len(A)>160:
        return False
    for x in range(xl,xh+1):
        yl = max(x+3,8195-x,ceildiv(x*K,t1))
        yh = x*K//t0
        yl += (1+x-yl)%2
        for y in range(yl,yh+1,2):
            B=exactrow(x,y,H)
            for p,q,r,h in A.tolist():
                stats['integer_checks']+=1
                V=[B[0],-B[p],-B[q],B[r],B[h]]
                if sum(V):
                    continue
                a=(y-x-1)//2
                ds=[a+j for j in (0,p,q,r,h)]
                if sum(b*d*d for b,d in zip(V,ds)):
                    continue
                g=math.gcd(*V)
                V=[b//g for b in V]
                m4=sum(b*d**4 for b,d in zip(V,ds))
                assert m4>0
                point=(x+y-1,ds,V,(0,0,m4))
                if point not in hits:
                    hits.append(point)
                    print("COUNTEREXAMPLE n,radii,primitive weights,moments",point,flush=True)
    return True

def visit(A,t0,t1,v0,v1,H):
    stats['boxes']+=1
    if stats['boxes']%256==0 and time.monotonic()-start>235:
        raise TimeoutError
    l,u,gl,gu=bounds(t0,t1,v0,v1,H)
    p,q,r,h=A.T
    keep=((Q+l[r]+l[h]<=u[p]+u[q]) & (Q+u[r]+u[h]>=l[p]+l[q]) &
          (gl[r]+gl[h]<=gu[p]+gu[q]) & (gu[r]+gu[h]>=gl[p]+gl[q]))
    if not np.any(keep):
        return
    A=A[keep]
    if exactbox(A,t0,t1,v0,v1,H):
        return
    dt,dv=t1-t0,v1-v0
    if dt<=1 and dv<=1:
        unresolved.update(map(tuple,A.tolist()))
        stats['unresolved']+=len(A)
    elif dt>1 and (dv<=1 or C*dt>=H*dv):
        tm=(t0+t1)//2
        visit(A,t0,tm,v0,v1,H)
        visit(A,tm,t1,v0,v1,H)
    else:
        vm=(v0+v1)//2
        visit(A,t0,t1,v0,vm,H)
        visit(A,t0,t1,vm,v1,H)

assert 4*D*Q < 2**63
completed=0
for H in range(6,D+1,2):
    A=np.array([(p,q,r,H) for p in range(1,H,2)
                for q in range(p+2,H,2) for r in range(q+1,H,2)],dtype=np.int16)
    try:
        visit(A,K//2,K,0,K,H)
    except TimeoutError:
        print("stopped during width",H,flush=True)
        break
    completed+=len(A)
    print("through width",H,"shapes",completed,"unresolved shapes",len(unresolved),
          "hits",len(hits),stats,"seconds",round(time.monotonic()-start,1),flush=True)
print("unresolved examples",sorted(unresolved)[:12],"hits",len(hits),flush=True)
```
