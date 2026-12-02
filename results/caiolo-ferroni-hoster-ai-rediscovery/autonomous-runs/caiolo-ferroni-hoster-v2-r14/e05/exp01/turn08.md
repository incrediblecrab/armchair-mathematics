```python
from itertools import combinations
from math import comb

# Single integer certificate for the sharp normalized inequality, for every
# toggle count. Keep the two line-occupancy histograms coupled through x.
def ceildiv(a,b):
    return -((-a)//b)

def evenpairs(t,n):
    a,b=divmod(t,n)
    return n*comb(a,2)+a*b

def make_forms(cap):
    out=[]
    for i,j,l in combinations(range(cap+1),3):
        triple=[]
        for a,b,c in ((i,j,l),(j,l,i),(l,i,j)):
            den=(a-b)*(a-c)
            assert 120%den==0
            d=120//den
            triple.append((a,d*b*c,d*(1-b-c),2*d))
        out.append(triple)
    return out

forms=[make_forms(5),make_forms(4)]
def vertices(b,N,T,M):
    # Lagrange interpolation of bin indicators on each vertex support.
    # Return 120 times the numbers of bins of occupancy 0 and 1.
    out=set()
    for tr in forms[b]:
        v=[(a,p*N+q*T+r*M) for a,p,q,r in tr]
        if all(z>=0 for _,z in v):
            d=dict(v)
            out.add((d.get(0,0),d.get(1,0)))
    return out

def cert(k):
    n=31+2*k
    p=comb(k,2)
    lo=max(evenpairs(3*k,31),p-56*k,evenpairs(3*(155-k),31)-3255+42*k)
    hi=min(p,21*k,comb(155-k,2)-3255+42*k,(42*k*k+11*k*(155-k))//310)
    ans=[None,None]
    for x in range(lo,hi+1):
        v0=vertices(0,3472,112*k,4*(p-x))
        v1=vertices(1,2170,56*k,4*x)
        if not v0 or not v1:
            continue
        singles=[z for z,_ in v1]
        eu=[(e,u+s) for e,u in v0 for s in {min(singles),max(singles)}]
        amin0=4096*(n-85)
        emin=ceildiv(min(e for e,u in eu),120)
        amax=amin0+64*(max(e for e,u in eu)//120)
        umin=ceildiv(min(u for e,u in eu),120)
        vpmax=5712*n-84*umin
        T,M=448*k,64*p-32*x
        zlo=max(0,3472-T+ceildiv(2*M,min(20,k))) if k else 3472
        zhi=3472-ceildiv(T*T,T+2*M) if T else 3472
        if k>135:
            zhi=0
        T,M=64*k,24*p+8*x
        blo=max(0,155-T)
        bhi=155-ceildiv(T*T,T+2*M) if T else 155
        if k>91:
            bhi=0
        if zlo>zhi:
            continue
        for b in range(blo,bhi+1):
            # b missing conjugate hyperplane pairs, J total selected
            # binary lines incident by containment with their traces.
            jl=max(0,7*k-7*(155-b),(k-84)*b)
            jh=min(7*k,7*b,k*b)
            if jl>jh:
                continue
            for i,(s,t) in enumerate(((1,0),(336,5))):
                # Objective s*D - t*A*W13. The coefficient of 4z is
                # s*(W3-A)-t*A, and 20*s-64*t is positive in both cases.
                zc=max(s*1456-t*amax,
                       s*(1616*n-115600+20*emin-16*(b+jh))-t*(amin0+64*emin))
                cz=4*zc*(zlo if zc>=0 else zhi)
                for J in {jl,jh}:
                    sa=16*(b+J)
                    svlo=28*b+20*J
                    ca=(s+t)*svlo-t*vpmax
                    const=s*1024*87040*n+ca*amin0-s*sa*4096*n+cz
                    ce=-s*1024*21*n+64*ca
                    cu=s*1024*(425-21*n)+s*64*sa
                    v=const+ceildiv(min(ce*e+cu*u for e,u in eu),120)
                    if ans[i] is None or v<ans[i]:
                        ans[i]=v
    assert None not in ans
    return tuple(ans)

bounds=[cert(k) for k in range(156)]
for i,name in enumerate(("D","336D-5AW13")):
    print(name,"minimum (bound,k)",min((r[i],k) for k,r in enumerate(bounds)),
          "strict-subset minimum",min((r[i],k) for k,r in enumerate(bounds[:-1])),
          "negative-bound k",[k for k,r in enumerate(bounds) if r[i]<0])
print("bounds by toggle count 0..12:",bounds[:13])
print("bounds at 153..155:",bounds[-3:])
```
