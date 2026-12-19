```python
from math import comb, gcd
from functools import lru_cache
from collections import Counter
import random

@lru_cache(maxsize=200000)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def grid(p,a,b,U,V,W):
    # Write A=p02=(1+x2)/x1, C0=p24=(A+x3)/x2,
    # E=p68=(1+x5)/x6, F=p46=(E+x4)/x5.
    # Clearing the respective Ptolemy denominators x3*x4, x3*x7,
    # x4*x7, x3*x4 gives numerators with x3,x4,x7 terms:
    # (C0*E, A*F, C0*F), (A,A,C0), (E,E,F), (C0*x5,A,C0).
    # U,V,W are color totals for x3,x4,x7 in these numerators.
    # a counts C0 factors contributing x3, b counts F factors contributing x4.
    r,s,t,d=p
    G=r+d
    L,R=G+s,r+t
    k,l=L-a,R-b
    assert U+V+W==sum(p) and 0<=a<=L and 0<=b<=R
    mass=21**r*7**(s+t)*8**d
    width=mass.bit_length()
    mask=(1<<width)-1
    # Each row is a carry-free packed polynomial in z; its degree after
    # smoothing is <= L+k. The row number is the y exponent.
    rows=[0]*(G+t+1)
    for gu in range(max(0,U-s-t), min(G,U)+1):
        for gv in range(max(0,G-gu-W,V-s-t), min(G-gu,V)+1):
            gw=G-gu-gv
            stw=W-gw
            if not 0<=stw<=s+t:
                continue
            base=C(G-gu,gv)*C(s+t-stw,U-gu)
            if not base:
                continue
            for tw in range(max(0,stw-s),min(t,stw)+1):
                sw=stw-tw
                z=gv+s-sw
                y=gu+t-tw
                left=C(L-z,a)
                if not left:
                    continue
                # Choose the b marked F factors before allocating gu U colors
                # within the r+d group. An r factor marked F cannot take U.
                right=sum(C(tw,b-m)*C(r,m)*C(G-m,gu)
                          for m in range(max(0,b-tw),min(r,b,G-gu)+1))
                n=base*C(s,sw)*C(t,tw)*left*right
                rows[y]+=n<<(width*z)
    Z=(1+(1<<width))**k
    out=[0]*(len(rows)+l)
    for y,row in enumerate(rows):
        if row:
            v=row*Z
            for f in range(l+1):
                out[y+f]+=C(l,f)*v
    return [[(row>>(width*z))&mask for z in range(L+k+1)] for row in out]

def g(p):
    r,s,t,d=p
    return (-r-s-d,r+s+d,-r-d,r,-r-t,0,-s)
def rep(p,alpha):
    y=[x-z for x,z in zip(alpha,g(p))]
    return (-y[1]-y[6],y[0],y[6],0,-y[5],y[4],y[0]-y[2])

# Independent regression against complete degree-eight slices obtained
# by sparse Ptolemy multiplication in the preceding run.
def lookup(p,alpha,j):
    r,s,t,d=p
    L,R=r+s+d,r+t
    a,b=alpha[0]+L,alpha[5]+R
    U,V,W=alpha[2]+L-a,alpha[3]+R+d-b,alpha[6]+s+t
    H=grid(p,a,b,U,V,W)
    if j==2:
        row=H[alpha[4]+R]
        start=-L
    else:
        row=[v[alpha[1]+L] for v in H]
        start=-R
    while row and row[-1]==0:
        row.pop()
    while row and row[0]==0:
        row.pop(0)
        start+=1
    return start,row
assert lookup((4,2,1,1),(-7,0,-4,-3,0,-5,-1),2)==(
    -5,[300,4700,26600,79950,146650,173950,135450,67850,20450,3150,150])
assert lookup((3,1,3,1),(-5,0,-2,-4,1,-6,-2),5)==(
    -4,[120,2560,15480,46260,80724,87444,59220,24060,5220,444,4])

rng=random.Random(761205)
def composition(n,m):
    cuts=[-1]+sorted(rng.sample(range(n+m-1),m-1))+[n+m-1]
    return [v-u-1 for u,v in zip(cuts,cuts[1:])]

def mark(n,mode):
    if mode==0: return 0
    if mode==1: return n
    if mode==2: return max(0,n-rng.randrange(4))
    if mode==3: return min(n,rng.randrange(4))
    return rng.randrange(n+1)

stats=Counter()
best={}
case_set=set()
def inspect(p,a,b,U,V,W):
    desc=(p,a,b,U,V,W)
    if desc in case_set: return
    case_set.add(desc)
    r,s,t,d=p
    L,R=r+s+d,r+t
    H=grid(*desc)
    stats['grids']+=1
    assert any(any(row) for row in H)
    for j,mat,offset in ((2,H,L),(5,zip(*H),R)):
        for f,row in enumerate(mat):
            nz=[i for i,c in enumerate(row) if c]
            if not nz: continue
            stats['slices']+=1
            lo,hi=nz[0],nz[-1]
            vals=row[lo:hi+1]
            stats['interior triples']+=max(0,hi-lo-1)
            gap=len(nz)!=hi-lo+1
            for i,(x,y,z) in enumerate(zip(vals,vals[1:],vals[2:]),1):
                num,den=y*y,x*z
                old=best.get(j)
                if gap or num<den or old is None or num*old[1]<den*old[0]:
                    q=lo+i-offset
                    q2,q5=(q,f-R) if j==2 else (f-L,q)
                    alpha=(a-L,q2,U+a-L,V+b-R-d,q5,b-R,W-s-t)
                    cert=(p,j,alpha,rep(p,alpha),lo-offset,tuple(vals))
                    if gap or num<den:
                        print("DEFECT powers,j,alpha,v0,start,slice:",cert,flush=True)
                        raise SystemExit
                    best[j]=(num,den,cert)

for N,reps in ((12,150),(24,200),(48,180),(80,140),(120,80)):
    for i in range(reps):
        if i%4==0:
            p=[1]*4
            p[(i//4)%4]+=N-4
        elif i%4==1:
            p=[N//4]*4
            p[0]+=N-sum(p)
        else:
            p=[1+u for u in composition(N-4,4)]
        colors=[composition(n,3) for n in p]
        (ru,rv,rw),(su,sv,sw),(tu,tv,tw),(du,dv,dw)=colors
        U,V,W=map(sum,zip(*colors))
        ci=ru+rw+sw+du+dw
        fj=rv+rw+tw
        a,b=mark(ci,rng.randrange(6)),mark(fj,rng.randrange(6))
        inspect(tuple(p),a,b,U,V,W)
    print("through degree",N,dict(stats),flush=True)
for j,(num,den,cert) in best.items():
    h=gcd(num,den)
    p,j,alpha,v0,start,vals=cert
    i=alpha[j-1]-start
    print("least tested ratio in direction",j,":",num//h, "/",den//h,
          "powers",p,"alpha",alpha,"v0",v0,"support",(start,start+len(vals)-1),
          "triple",vals[i-1:i+2])
```
