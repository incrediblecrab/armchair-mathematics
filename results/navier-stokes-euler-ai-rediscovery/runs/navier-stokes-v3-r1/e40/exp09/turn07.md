```python
from sympy.polys.rings import ring
from sympy import QQ
from math import comb

R,z,w=ring("z,w",QQ)
N,cap=8,10
def tr(p,n=cap):
    return R.from_dict({e:c for e,c in p.items() if sum(e)<=n})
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
            out+=c*cache[e]
        return out
    return sub

q=(z+w)/2; sig=(w-z)/4; H=z*w/4; kappa=QQ(25,3)
cs=[QQ(0),QQ(-4,3),QQ(755,36),QQ(17825,432),QQ(93125,324),QQ(2009125,1944)]
def c_of(H):
    p=R.zero
    for a in reversed(cs): p=mul(p,H)+a
    return p
cp=sum((j*a*H**(j-1) for j,a in enumerate(cs) if j),R.zero)
x=q-kappa*sig**2+c_of(H); gam=tr(1+cp*q/2)
om=mul(1-5*H,series(-2*x))-QQ(1,2)
G=mul(gam,om-QQ(1,2))
assert all(a!=b for a,b in G)
T=R.from_dict({(a,b):-c/(a-b) for (a,b),c in G.items()})
L=mul(cp,sig)
u=mul(z,series(-L,True)); v=mul(w,series(L,True))
assert tr(u.diff(z)*v.diff(w)-u.diff(w)*v.diff(z)-gam,cap-1)==0
E2=series(2*T,True)
fac=8*mul(E2,series(1-gam))
lz=mul(fac,v.diff(w)); lw=-mul(fac,v.diff(z))
Q=z
for _ in range(cap+1): Q=z+kappa*w*w-c_of(tr(Q*Q/4-w*w))
to_phys=substitution(Q-2*w,Q+2*w)
to_level=substitution(x,sig)
Z1=to_phys(mul(x.diff(z),lz)+mul(x.diff(w),lw))
Z2=to_phys(-mul(T.diff(z),lz)-mul(T.diff(w),lw))
Z3=to_phys((lz-lw)/4)
J=series(-2*z)
B=to_phys(mul(v,E2))
up,tp,vp=map(to_phys,(u,T,v))
def row(p,j):
    return R.from_dict({(a,0):c for (a,b),c in p.items() if b==j})
def wave(drive,A,b):
    p=row(drive*Z3-2*mul(J,A)-5*b,0)
    d=tr(R.from_dict({(a+1,j):c/(a+1) for (a,j),c in p.items()}),N)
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

# Resonant part of a mode-two vector in (u,v,theta-iT):
# shifts b-a = 0,2,1 respectively. The Jacobian gam and exponential
# undo the angle change when extracting diagonal coefficients in z,w.
weights=[mul(gam,series(-2*T-j*L,True)) for j in range(3)]
def component(W,j):
    A,b,d=W
    p=(up,tp,vp)[j]
    f=mul(A,p.diff(z))-mul(b,p.diff(w))
    if j==1: f+=mul(J,d)
    return tr(mul(weights[j],to_level(f)),N)
def diagonal(p,j):
    return [p.get((k,k+j),QQ(0)) for k in range((N-j)//2+1)]
knobs={}
for m in range(1,N+1):
    j=1 if m%2 else 2
    k=(m-j)//2
    D=wave(0,z**m,-z**m)
    slope=diagonal(component(D,j),j)[k]
    assert slope==QQ((-4 if j==1 else 3)*comb(m,k)*3**k,4**m)
    knobs[m]=(j,k,D,slope)
for drive,base in [(1,0),(0,1)]:
    W=wave(drive,R.one*base,R.zero)
    for j,k,D,slope in knobs.values():
        delta=-diagonal(component(W,j),j)[k]/slope
        W=tuple(p+delta*d for p,d in zip(W,D))
    reson=[diagonal(component(W,j),j) for j in range(3)]
    assert reson[0][0]==base
    assert not any(reson[0][1:]+reson[1]+reson[2])
    A,b,d=W
    S=mul(A,B.diff(z))-mul(b,B.diff(w))+2*mul(mul(d,J),B)
    S=tr(mul(mul(gam,series(-4*T-2*L,True)),to_level(S)),N)
    assert not any(diagonal(S,2))
    print("driven" if drive else "homogeneous", "resonant components [u/i, theta', v/i]:",
          [[str(c) for c in r] for r in reson],
          "corrected scalar orbit residues:",[str(c) for c in diagonal(S,2)])
```

