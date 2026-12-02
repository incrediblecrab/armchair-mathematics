```python
from itertools import combinations
from math import comb
from fractions import Fraction

# Close the gaps in the sharper normalized test by optimizing e and u
# jointly, conditional on x, instead of separately bounding D and A*W13.
def ceildiv(a,b):
    return -((-a)//b)

def balanced(t,n):
    if n==0:
        return 0 if t==0 else 10**20
    a,b=divmod(t,n)
    return n*comb(a,2)+a*b

def vertices(cap,N,T,M):
    # The occupancy histogram has fixed moments N,T,M=sum binom(j,2).
    # At a vertex at most three bins are occupied. Return the possible
    # (120*count[0],120*count[1]) at vertices, not a bounding rectangle.
    out=set()
    for i,j,l in combinations(range(cap+1),3):
        triple=(i,j,l)
        v={}
        for a,b,c in ((i,j,l),(j,l,i),(l,i,j)):
            den=(a-b)*(a-c)
            assert 120%den==0
            v[a]=(120//den)*(2*M+(1-b-c)*T+b*c*N)
        if min(v.values())>=0:
            out.add((v.get(0,0),v.get(1,0)))
    return out

# Independently check the two pair-intersection constants for binary
# line/plane disjointness; GL(5,2) is transitive on each pair type.
ps={frozenset((a,b,c,a^b,a^c,b^c,a^b^c))
    for a,b,c in combinations(range(1,32),3) if a^b!=c}
def disjoint(a,b):
    return {f for f in ps if f.isdisjoint((a,b,a^b))}
s=disjoint(1,2)
assert (len(s),len(s&disjoint(1,4)),len(s&disjoint(4,8)))==(64,32,24)

def certificate(k):
    n=31+2*k
    p=comb(k,2)
    lo=max(balanced(3*k,31),p-56*k,balanced(3*(155-k),31)-3255+42*k)
    hi=min(p,21*k,comb(155-k,2)-3255+42*k,(42*k*k+11*k*(155-k))//310)
    A0,W0=4096*(n-85),4096*n
    ret=None
    for x in range(lo,hi+1):
        poly=vertices(5,3472,112*k,4*(p-x))
        singles={a for a,_ in vertices(4,2170,56*k,4*x)}
        if not poly or not singles:
            continue
        eu=[(e,u+v) for e,u in poly for v in {min(singles),max(singles)}]
        emin=ceildiv(min(e for e,u in eu),120)
        amax=A0+64*(max(e for e,u in eu)//120)
        umin=ceildiv(min(u for e,u in eu),120)
        vmax=5712*n-84*umin
        m=min(k,20)
        T,M=448*k,64*p-32*x
        zlo=max(0,3472-T+ceildiv(2*M,m)) if m else 3472
        zhi=3472-ceildiv(T*T,T+2*M) if T else 3472
        if zlo>zhi:
            continue
        # The number of selected lines disjoint from a binary plane
        # has first moment 64k, second factorial moment 24p+8x.
        T,M=64*k,24*p+8*x
        bmax=155-ceildiv(T*T,T+2*M) if T else 155
        if k>91:
            bmax=0
        for b in range(max(0,155-64*k),bmax+1):
            # j_F = # selected lines contained in F. Its first moment
            # is 7k and its second factorial moment exactly x. J sums
            # j_F over the b planes giving missing hyperplane pairs.
            jl=max(0,7*k-7*(155-b),(k-84)*b)
            jh=min(7*b,7*k,k*b)
            feasible=[J for J in range(jl,jh+1)
                      if balanced(J,b)+balanced(7*k-J,155-b)<=x]
            if not feasible:
                continue
            jl,jh=feasible[0],feasible[-1]
            # R=336D-5*A*W13. The z coefficient before its factor 4 is
            # 336d3-5A. Both inequalities used here hold simultaneously.
            zcoeff=max(336*1456-5*amax,
                       336*(1616*n-115600+20*emin-16*(b+jh))-5*(A0+64*emin))
            rz=4*zcoeff*(zlo if zcoeff>=0 else zhi)
            for J in {jl,jh}:
                sa=16*(b+J)
                # For j selected lines in a Fano plane, at least j of
                # its seven points are missed by at least one of them
                # (also true for j=0). So v_F-a_F >= 6+2j.
                svlo=28*b+20*J
                ca=341*svlo-5*vmax
                const=336*1024*87040*n+ca*A0-336*sa*W0+rz
                ce=-336*1024*21*n+64*ca
                cu=336*1024*(425-21*n)+336*64*sa
                value=const+ceildiv(min(ce*e+cu*u for e,u in eu),120)
                if ret is None or value<ret[0]:
                    ret=(value,x,b,J)
    assert ret is not None
    return ret

gaps=[8,23,24,25,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42]
for k in [0,*gaps,155]:
    print("k, lower bound on 336D-5AW13, extremal relaxation (x,b,J):",
          k,certificate(k),flush=True)
```
