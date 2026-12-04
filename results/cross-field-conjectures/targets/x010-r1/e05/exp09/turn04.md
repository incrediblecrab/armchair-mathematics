```python
from math import isqrt
from collections import Counter

# Exact outward-rounded intervals; endpoints stored as integers in units 2^-72.
W = 1 << 72
def ceildiv(x,y): return -((-x)//y)
class I:
    __slots__ = ("l","h")
    def __init__(self,l,h): self.l,self.h=l,h
    def __add__(a,b):
        b=iv(b); return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+(-iv(b))
    def __rsub__(a,b): return iv(b)+(-a)
    def __mul__(a,b):
        b=iv(b); p=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return I(min(p)//W,ceildiv(max(p),W))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=iv(b)
        if b.l<=0<=b.h: raise ArithmeticError("divisor contains zero")
        return a*I(W*W//b.h,ceildiv(W*W,b.l))
    def __rtruediv__(a,b): return iv(b)/a
def iv(x): return x if isinstance(x,I) else I(W*x,W*x)
def q(x,y): return iv(x)/y
def sqrt(x):
    if x.l<0: raise ArithmeticError("radicand not separated")
    n=isqrt(x.h*W)
    return I(isqrt(x.l*W), n+(n*n!=x.h*W))
def gauss(A,y):
    T=[list(r)+[v] for r,v in zip(A,y)]
    n=len(T)
    for j in range(n):
        i=max(range(j,n),key=lambda i:max(T[i][j].l,-T[i][j].h))
        T[j],T[i]=T[i],T[j]
        p=T[j][j]
        T[j][j:]=[v/p for v in T[j][j:]]
        for i in range(n):
            if i==j: continue
            p=T[i][j]
            T[i][j+1:]=[a-p*b for a,b in zip(T[i][j+1:],T[j][j+1:])]
    return [r[-1] for r in T]

z,o=iv(0),iv(1)
k=q(5,11)
H,D,R=(-o,o),(q(1,4),q(-31,16)),(o,o)
bl,tl=(q(-5,4),q(-13,16)),(q(-5,4),z)
br,tr=(q(5,4),q(-11,16)),(q(5,4),z)

def certify(t):
    a,b=10-11*t,14-13*t
    l=-14/(a+sqrt(a*a-84*(1-t)))
    n=18/(b+sqrt(b*b-180*(1-t)))
    L=(l,-(7+3*l)/4); N=(n,-(9-5*n)/4); M=(4/(16-47*t),o)
    X=[H,L,D,M,R,N]
    margins=[l-bl[0],D[0]-l,n-D[0],br[0]-n,M[0]+1,1-M[0]]
    def K(h,x):
        u,v=x
        return ((1-t)*u-h[0])*v+t*h[1]*u
    # K(H,L)=K(D,M)=K(R,N)=0 by their quadratic/linear formulas.
    for h,x in [(H,L),(D,M),(R,N)]:
        # d=(x_u-h_u)/t=x_u*(x_v-h_v)/x_v; valid also by continuity at t=0.
        d=x[0]*(x[1]-h[1])/x[1]
        margins.extend([16-d,16+d,-h[1]*x[1]])
    A=[]; rhs=[]
    for i,(u,v) in enumerate(X):
        A.append([u*u-k*v*v,u,v,u*v,K(D,(u,v)) if i<2 else z,-o])
        rhs.append(-k*v*v)
    alpha,c,d,w,e,C=gauss(A,rhs)
    margins.extend([alpha,1-alpha,e])

    # Coefficients multiply t*K_h^(paper). Outside H-L use -1 on
    # the negative side (a positive hinge minus a globally rigid field).
    # D-M uses +e on its positive side; R-N uses +2 on its positive side.
    cells=[([H,L,D,M],1,H,0),([D,N,R,M],0,R,0),
           ([H,tl,bl,L],1,H,-1),([N,br,tr,R],0,R,2)]
    for cell,left,h,beta in cells:
        gs=[]
        for x in cell:
            if any(x is y for y in X):
                gs.append(z)  # exactly zero by the six equations and three leaf identities
            else:
                u,v=x
                g=C-alpha*u*u-(1-alpha)*k*v*v-c*u-d*v-w*u*v-left*e*K(D,x)-beta*K(h,x)
                margins.append(g); gs.append(g)
        for i,x in enumerate(cell):
            j=(i+1)%len(cell); y=cell[j]
            u,v=x[0]-y[0],x[1]-y[1]
            # Twice the middle Bernstein coefficient of the gap on this edge.
            margins.append(gs[i]+gs[j]+alpha*u*u+(1-alpha)*k*v*v+
                           (w+(left*e+beta)*(1-t))*u*v)

    # Given the two bridge conductances E,G, determine the two masses
    # in each hub/leaf group from its resultant external force.
    def raw(E,G):
        f=[E*(H[i]-D[i]) for i in (0,1)]
        g=[G*(R[i]-D[i]) for i in (0,1)]
        p=[]
        for h,x,(u,v) in [(H,L,f),(D,M,[-f[i]-g[i] for i in (0,1)]),(R,N,g)]:
            det=h[0]*x[1]-h[1]*x[0]
            p.extend([(u*x[1]-t*v*x[0])/det,(t*v*h[0]-u*h[1])/det])
        return p
    P,Q=raw(o,z),raw(z,o)
    def diff(p): return sum(m*(u*u-k*v*v) for m,(u,v) in zip(p,X))
    dp,dq=diff(P),diff(Q)
    det=sum(P)*dq-sum(Q)*dp
    E,G=dq/det,-dp/det
    margins.extend([E,G]+[E*p+G*qv for p,qv in zip(P,Q)])
    return min(v.l for v in margins)

hist=Counter()
lowest=W
stack=[(0,W//16,0)]
while stack:
    lo,hi,depth=stack.pop()
    try: margin=certify(I(lo,hi))
    except ArithmeticError: margin=-W
    if margin>W//256:
        hist[depth]+=1
        lowest=min(lowest,margin)
    else:
        if depth>=22:
            raise RuntimeError(("unresolved interval",lo,hi,depth,margin))
        mid=(lo+hi)//2
        stack.extend([(lo,mid,depth+1),(mid,hi,depth+1)])
assert sum(count*(1<<(max(hist)-depth)) for depth,count in hist.items())==1<<max(hist)
print("Whole [0,1/16] certified; dyadic leaf counts by depth:",sorted(hist.items()))
print("All required strict margins > 1/256; least interval lower endpoint:",lowest,"/ 2^72")
```
