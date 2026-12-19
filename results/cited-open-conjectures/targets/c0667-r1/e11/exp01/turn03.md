```python
from pathlib import Path
w = Path("/tmp/comet61_mp88dmt1")
extra = r'''
P = 1 << 60
Q2 = Q*Q
Q4 = Q2*Q2

@lru_cache(maxsize=60000)
def tail(s,j):
    a,b=0,1
    for _ in range(j):
        a,b=b,s*b-Q2*a
    return a,b

def twohub_ok(s,a,b,j):
    # At z=s/Q >= 2, eliminate the leaves and the j-vertex tail.
    # The tail and a leaves meet the first hub, b leaves the second.
    prev,cur=tail(s,j)
    ss=s*s
    f=(ss-a*Q2)*cur-s*Q2*prev
    g=ss-b*Q2
    return f>0 and g>0 and f*g >= Q2*ss*cur

def cap(k,d,t,old):
    v=k-t
    def ok(s):
        return (twohub_ok(s,v-1,t,d) and
                (not d or twohub_ok(s,t,v,d-1)))
    if not ok(old): return old
    lo,hi=2*Q,old
    if ok(lo): return lo
    while hi-lo>1:
        s=(lo+hi)//2
        if ok(s): hi=s
        else: lo=s
    return hi

@lru_cache(None)
def classes(k,d):
    # With t misplaced children, replace their parents' coordinates
    # in the Rayleigh sum by the largest coordinate M outside p.
    # Assign the K-t largest off-path coordinates as children of p;
    # if M is off-path, one of these children realizes M. The remaining
    # t may all be made leaves at M. This gives a two-hub upper bound.
    # When M is on the handle, site 1 is extremal: for z>max(2,r_base)
    # the diagonal Green entries of broom(K-t,d) decrease down the handle.
    # Across each edge the left cavity response is >=q (K-t>=2);
    # the right, a finite bare-path response, is <q, q+1/q=z.
    # The two diagonal entries are these responses divided by the same
    # positive 1-left*right. Adding t leaves is a diagonal t/z update.
    # Also valid for any t'<=t, by bounding t-t' more parents by p.
    hi=broom(k,d,Q)[1]
    out=[]
    for t in range(k+int(d>0)-2):
        v=k-t
        hi=min(hi,(v+int(d>0))*Q)
        if t: hi=cap(k,d,t,hi)
        lo=max(2*Q+Q//162,broom(v,d,Q)[0])
        if lo<=hi:
            out.append((t,lo,hi))
    return out

@lru_cache(None)
def deletion(d,t):
    # Scaled upper bound on rho(H-p)^2 by both the residual edge
    # count and the path budget Phi(t), rounded upwards.
    if d<=1: return t*Q2
    z=(t*t+4)*Q4
    return min((d-1+t)*Q2,2*Q2+isqrt(z-1)+1)

@lru_cache(maxsize=300000)
def mass(k,d,t,l,h):
    order=k+d+1
    m=max(P//order, P*l*(l-Q)//(2*Q*((order-1)*Q-l)))
    if l<=4*Q:
        m=max(m,2*P*(l-2*Q)//(k*Q))
    else:
        m=max(m,P*l*l//(4*k*Q2))
    diff=l*l-deletion(d,t)
    if diff>0:
        D=diff*diff
        m=max(m,P*D//(2*(D+(t+int(d>=2))*Q4)))
    return transfer(d,h)*m//P

def screening(n):
    best=None
    bad=[]
    zero=[]
    u=UN[n]
    den=(u*A)**2
    count=0
    for (k,d),(v,e) in coarse(n):
        for t,l,h in classes(k,d):
            for f,b,c in classes(v,e):
                if (k,d)==(v,e) and f<t: continue
                # A nonoverlapping pair of integer-Q intervals already
                # has separation >=1/Q>U. Otherwise delta_lower=0.
                if max(l,b)>min(h,c): continue
                left=mass(k,d,t,max(l,b-1),min(h,c+1))
                right=mass(v,e,f,max(b,l-1),min(c,h+1))
                prod=left*right
                key=(k,d,t,v,e,f)
                if t or f or not d or not e:
                    count+=1
                    if best is None or (prod,key)<best: best=(prod,key)
                    if prod*B*B<=den: bad.append(key)
                elif prod*B*B<=den:
                    zero.append(key)
    prod,key=best
    ratio=F(prod*B*B,den)
    return count,ratio,key,bad,zero
'''
with (w/"screen.py").open("a") as out:
    out.write(extra)
exec((w/"screen.py").read_text())
for n in range(61,67):
    cnt,r,key,bad,zero=screening(n)
    print(n,"overlapping positive buckets in coarse list",cnt,
          "floor(10^6 * least certified ratio)",(10**6*r)//1,
          "at (K,d,t;K,d,t)",key,
          "positive survivors",len(bad),bad[:8],
          "broom survivors",len(zero),flush=True)
```
