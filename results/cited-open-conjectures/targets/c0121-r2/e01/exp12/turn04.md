```python
from math import comb
from collections import defaultdict
import numpy as np

# After fixing U,V,b, keep the color count h_i before the two binomial
# convolutions. If h_i is log-concave with interval support, this certifies
# EVERY choice of a and every x2/x5 slice over these U,V,b, not a sample.
# Coordinates of an array entry are (U,V,b,i).
terms = (
    ((1,0,0,0),(0,1,0,1),(0,1,1,1),(0,0,0,0),(0,0,1,0)),
    ((1,0,0,1),(0,1,0,1),(0,0,0,0)),
    ((1,0,0,0),(0,1,0,0),(0,0,0,0),(0,0,1,0)),
    ((1,0,0,0),(0,1,0,1),(0,0,0,0)),
)
D=24
assert 5**D < 2**56  # absolute bound on every array entry
M=np.uint64(2**32-1)
def step(H,t):
    dims=tuple(n+max(o[j] for o in terms[t]) for j,n in enumerate(H.shape))
    K=np.zeros(dims,dtype=np.uint64)
    for o in terms[t]:
        K[tuple(slice(k,k+n) for k,n in zip(o,H.shape))]+=H
    return K
def hi(x,y):
    # High 64 bits of x*y. The cross-term sum fits since x,y < 2^56.
    l,k=x&M,y&M
    h,j=x>>32,y>>32
    return h*j+((h*k+j*l+((l*k)>>32))>>32)
def failed_rows(H):
    pos=H!=0
    starts=pos[...,0]+np.count_nonzero(pos[...,1:] & ~pos[...,:-1],axis=-1)
    fail=starts>1
    inside=0
    if H.shape[-1]>=3:
        l,m,r=H[...,:-2],H[...,1:-1],H[...,2:]
        inside=np.count_nonzero((l!=0)&(r!=0))
        bad=m*m<l*r
        if H.max()>M:
            hot=(l|m|r)>M
            x,y,z=l[hot],m[hot],r[hot]
            A,B=hi(y,y),hi(x,z)
            bad[hot]=(A<B)|((A==B)&bad[hot])
        fail |= np.any(bad,axis=-1)
    return int(np.count_nonzero(starts)),int(inside),np.argwhere(fail)

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def coeff(p,u,v,a,b,h,q2,q5):
    r,s,t,d=p
    L,R=r+s+d,r+t
    return sum(int(z)*C(L-i,a)*C(L-a,q2+L-i)*C(R-b,q5+R-u-v+i)
               for i,z in enumerate(h) if z)
def check_regression(p,alpha,j,start,expected):
    H=np.ones((1,1,1,1),dtype=np.uint64)
    for t,n in enumerate(p):
        for _ in range(n):
            H=step(H,t)
    r,s,t,d=p
    L,R=r+s+d,r+t
    a,b=alpha[0]+L,alpha[5]+R
    u,v=alpha[2]+L-a,alpha[3]+R+d-b
    h=H[u,v,b]
    vals=[coeff(p,u,v,a,b,h,q if j==2 else alpha[1],q if j==5 else alpha[4])
          for q in range(-sum(p)*2,sum(p)*2+1)]
    assert [(k-2*sum(p),x) for k,x in enumerate(vals) if x]==list(zip(range(start,start+len(expected)),expected))
check_regression((4,2,1,1),(-7,0,-4,-3,0,-5,-1),2,-5,
                 [300,4700,26600,79950,146650,173950,135450,67850,20450,3150,150])
check_regression((3,1,3,1),(-5,0,-2,-4,1,-6,-2),5,-4,
                 [120,2560,15480,46260,80724,87444,59220,24060,5220,444,4])

def vrep(p,A):
    r,s,t,d=p
    g=(-r-s-d,r+s+d,-r-d,r,-r-t,0,-s)
    y=[x-z for x,z in zip(A,g)]
    return (-y[1]-y[6],y[0],y[6],0,-y[5],y[4],y[0]-y[2])
def check_smoothed(p,u,v,b,h):
    r,s,t,d=p
    L,R=r+s+d,r+t
    for a in range(L+1):
        H=[[coeff(p,u,v,a,b,h,q2,q5) for q2 in range(-L,L-a+1)]
           for q5 in range(-R,r+s+t+d+1)]
        for j,mat,offset in ((2,H,L),(5,zip(*H),R)):
            for f,row in enumerate(mat):
                nz=[i for i,x in enumerate(row) if x]
                if not nz: continue
                lo,hi=nz[0],nz[-1]
                for i in range(lo+1,hi):
                    if row[i]==0 or row[i]**2<row[i-1]*row[i+1]:
                        q2,q5=(i-L,f-R) if j==2 else (f-L,i-R)
                        A=(a-L,q2,u+a-L,v+b-R-d,q5,b-R,sum(p)-u-v-s-t)
                        print("FULL LAURENT DEFECT powers,j,alpha,v0,start,slice",
                              p,j,A,vrep(p,A),lo-offset,list(row[lo:hi+1]),flush=True)
                        raise SystemExit

stats=defaultdict(lambda:[0,0,0,0])
def walk(p,H,start,prev,limit):
    n=sum(p)
    if n>prev:
        nr,ni,bad=failed_rows(H)
        st=stats[n]
        st[0]+=1
        st[1]+=nr
        st[2]+=ni
        st[3]+=len(bad)
        for u,v,b in bad.tolist():
            check_smoothed(p,u,v,b,H[u,v,b])
    if n<limit:
        for t in range(start,4):
            q=list(p)
            q[t]+=1
            walk(tuple(q),step(H,t),t,prev,limit)

prev=-1
for limit in (8,14,18,21,D):
    walk((0,0,0,0),np.ones((1,1,1,1),dtype=np.uint64),0,prev,limit)
    assert sum(s[0] for s in stats.values())==comb(limit+4,4)
    print("through total degree",limit,
          "powers / nonempty color profiles / neighboring positive endpoints tested / profiles requiring full smoothing:",
          tuple(map(sum,zip(*stats.values()))),flush=True)
    prev=limit
```
