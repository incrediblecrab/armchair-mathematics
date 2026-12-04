```python
from sympy.polys.rings import ring
from sympy import QQ
from math import comb

R,z,w=ring("z,w",QQ)
N=8
cap=10
def tr(p,n=cap):
    return R.from_dict({e:v for e,v in p.items() if sum(e)<=n})
def mul(a,b):
    return tr(a*b)
def series(p,exp=False):
    assert not p.get((0,0),0)
    ans=term=R.one
    for j in range(1,cap+1):
        term=mul(term,p)
        if exp: term=term/j
        ans+=term
    return ans
def substitution(a,b):
    A=[R.one]; B=[R.one]
    for _ in range(cap):
        A.append(mul(A[-1],a)); B.append(mul(B[-1],b))
    cache={}
    def sub(p):
        out=R.zero
        for e,c in p.items():
            if sum(e)>cap: continue
            if e not in cache: cache[e]=mul(A[e[0]],B[e[1]])
            out+=cache[e]*c
        return out
    return sub

q=(z+w)/2
sig=(w-z)/4                     # physical y = i sig
H=z*w/4
kappa=QQ(25,3)
cs=[QQ(0),QQ(-4,3),QQ(755,36),QQ(17825,432),QQ(93125,324),QQ(2009125,1944)]
def c_of(H):
    v=R.zero
    for a in reversed(cs): v=mul(v,H)+a
    return v
cp=sum((j*a*H**(j-1) for j,a in enumerate(cs) if j),R.zero)
x=q-kappa*sig**2+c_of(H)
gam=tr(1+cp*q/2)
om=mul(1-5*H,series(-2*x))-QQ(1,2)
G=mul(gam,om-QQ(1,2))
assert all(a!=b for a,b in G)
T=R.from_dict({(a,b):-c/(a-b) for (a,b),c in G.items()})
u=mul(z,series(-mul(cp,sig),True))
v=mul(w,series(mul(cp,sig),True))
assert tr(u.diff(z)*v.diff(w)-u.diff(w)*v.diff(z)-gam,cap-1)==0
E2=series(2*T,True)
B=mul(v,E2)
# In straight coordinates (u,v,theta-iT), use Z^u=8i, Z^v=Z^theta'=0
# as amplitudes of exp(2i theta'). Pull Z back to the original coordinates.
fac=8*mul(E2,series(1-gam))
lz=mul(fac,v.diff(w)); lw=-mul(fac,v.diff(z))
Z1=mul(x.diff(z),lz)+mul(x.diff(w),lw)   # Z^x/i
Z2=-mul(T.diff(z),lz)-mul(T.diff(w),lw)  # Z^theta
Z3=(lz-lw)/4                            # Z^y
weight=mul(gam,series(-4*T-2*mul(cp,sig),True))

# Reuse ring variables as (physical x, physical y/i) for Cauchy evolution.
Q=z
for _ in range(cap+1): Q=z+kappa*w*w-c_of(tr(Q*Q/4-w*w))
to_phys=substitution(Q-2*w,Q+2*w)
to_level=substitution(x,sig)
Z1,Z2,Z3,Bp=map(to_phys,(Z1,Z2,Z3,B))
J=series(-2*z)
assert tr(Z1.diff(z)+2*Z2-Z3.diff(w),N-1)==0
hp=to_phys(H); X=hp.diff(w); Y=hp.diff(z); O=to_phys(om)
assert tr(O*Z3-Y*Z2-Bp.diff(z),N)==0
assert tr(Y*Z1-X*Z3-2*Bp,N)==0
assert tr(X*Z2-O*Z1+Bp.diff(w),N)==0

def row(p,j):
    return R.from_dict({(a,0):c for (a,b),c in p.items() if b==j})
def int_x(p):
    return R.from_dict({(a+1,b):c/(a+1) for (a,b),c in p.items()})
def wave(drive,A,b):
    # W=(i A, J d, b) in (x,theta,y). Set d(0,0)=0.
    d=tr(int_x(row(drive*Z3-2*mul(J,A)-5*b,0)),N)
    for j in range(N):
        aj=row((1+2*z)*(drive*Z2+b.diff(z))-5*d,j)
        bj=row(A.diff(z)+2*mul(J,d),j)
        dj=row(drive*Z1-2*b-5*A,j)
        A,b,d=[p+tr(c*w**(j+1)/(j+1),N) for p,c in zip((A,b,d),(aj,bj,dj))]
    eq=[2*b+d.diff(w)+5*A-drive*Z1,
        mul(J,A.diff(w))-b.diff(z)+5*mul(J,d)-drive*Z2,
        d.diff(z)+2*mul(J,A)+5*b-drive*Z3,
        A.diff(z)-b.diff(w)+2*mul(J,d)]
    assert all(tr(e,N-1)==0 for e in eq)
    return A,b,d
def source(W):
    A,b,d=W
    S=mul(A,Bp.diff(z))-mul(b,Bp.diff(w))+2*mul(mul(d,J),Bp)
    return tr(mul(weight,to_level(S)),N)
def res(S,k):
    return S.get((k,k+2),QQ(0))
for drive,base in [(1,0),(0,1)]:
    A0=R.one*base; b0=R.zero
    knobs=[]
    for k in range(N//2):
        m=2*k+2
        err=res(source(wave(drive,A0,b0)),k)
        slope=res(source(wave(0,z**m,-z**m)),k)
        assert slope==QQ(3*comb(m,k)*3**k,4**m)
        knobs.append(-err/slope)
        A0+=knobs[-1]*z**m; b0-=knobs[-1]*z**m
    S=source(wave(drive,A0,b0))
    assert all(res(S,k)==0 for k in range(N//2))
    F=R.from_dict({(a,b):-v/(a-b+2) for (a,b),v in S.items()})
    assert z*F.diff(z)-w*F.diff(w)+2*F+S==0
    print("driven" if drive else "homogeneous torque variation",
          "knobs:",[str(c) for c in knobs],
          "corrected orbit resonances through degree",N,": zero")
```
