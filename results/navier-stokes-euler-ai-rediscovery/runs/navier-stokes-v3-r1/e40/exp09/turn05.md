```python
from sympy.polys.rings import ring
from sympy import QQ

# q+2iy=z, q-2iy=w; H=zw/4. Work in level coordinates:
# x=q+(25/3)y^2+c(H), and gamma=dx/dq at fixed y.
R,z,w=ring("z,w",QQ)
N=10
def tr(p,n=N):
    return R.from_dict({e:v for e,v in p.items() if sum(e)<=n})
def mul(a,b):
    return tr(a*b)
def series(p,exponential=False):
    assert not p.get((0,0),0)
    ans=term=R.one
    for j in range(1,N+1):
        term=mul(term,p)
        if exponential: term=term/j
        ans+=term
    return ans
q=(z+w)/2
sig=(w-z)/4  # y=i*sig
H=z*w/4
def frame(cs):
    c=sum((a*H**j for j,a in enumerate(cs) if j),R.zero)
    cp=sum((j*a*H**(j-1) for j,a in enumerate(cs) if j),R.zero)
    x=q-QQ(25,3)*sig**2+c
    gam=tr(1+cp*q/2)
    om=mul(1-5*H,series(-2*x))-QQ(1,2)
    return cp,gam,om,mul(gam,om-QQ(1,2))
cs=[QQ(0)]
for k in range(1,N//2+1):
    def mean(ak):
        return 4**k*frame(cs+[ak])[-1].get((k,k),QQ(0))
    p=mean(QQ(0))
    slope=mean(QQ(1))-p
    assert slope==-2*(k+1)
    cs.append(-p/slope)
cp,gam,om,G=frame(cs)
assert all(a!=b for (a,b) in G)
# theta'=theta-i*T, psi=arg(z)+c'(H)y. Both corrections are periodic.
# Dphi = i D, D=z*d_z-w*d_w. We need -D T=gamma*(Omega-1/2).
T=R.from_dict({(a,b):-v/(a-b) for (a,b),v in G.items()})
def D(p):
    return z*p.diff(z)-w*p.diff(w)
assert -D(T)==G
Z=mul(z,series(-cp*sig,True))
W=mul(w,series(cp*sig,True))
assert tr(Z.diff(z)*W.diff(w)-Z.diff(w)*W.diff(z)-gam,N-1)==0
B=mul(W,series(2*T,True))
assert tr(D(B)+2*mul(mul(gam,om),B))==0
print("c_1,...,c_5:", [str(a) for a in cs[1:]])
print("period defects for theta' through degree",N,": zero")
print("meridional area Jacobian verified through degree",N-1)
print("primary transported B (beta=1) residual through degree",N,": zero")
```
