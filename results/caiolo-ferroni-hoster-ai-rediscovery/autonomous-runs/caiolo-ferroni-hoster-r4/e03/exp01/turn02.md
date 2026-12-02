```python
from math import comb
from functools import cache
from itertools import product
import numpy as np

# Universal rank-nine test. W[j,k] multiplies binom(n,j)binom(m,k).
# No interpolation in the field size is used to construct G.
@cache
def gb(i,h,q):
    if h==0 or h==i:
        return 1
    return gb(i-1,h-1,q)+q**h*gb(i-1,h,q)

@cache
def times_geom(P,d):
    # Multiply in gamma coordinates by 1+x+...+x^d.
    V=[0]*(len(P)+d//2)
    for k in range(d//2+1):
        z=(-1)**k*comb(d-k,k)
        for j,g in enumerate(P):
            V[k+j]+=z*g
    return tuple(V)

def add(V,P,z):
    for j,g in enumerate(P):
        V[j]+=z*g

def weights(q):
    @cache
    def low(i,s):
        if i+s==0:
            return (1,)
        V=[0]*(1+(i+s)//2)
        for h,z in product(range(i+1),range(s+1)):
            d=i+s-h-z
            if d:
                add(V,times_geom(low(h,z),d),-gb(i,h,q)*comb(s,z))
        return tuple(V)

    full={}
    for u,v in product(range(3),repeat=2):
        r=5+u+v
        top=int(r==9)
        W={}
        def term(j,k,P,z):
            V=W.setdefault((j,k),[0]*(1+(r-top)//2))
            add(V,P,z if top else -z)

        for i in range(5):
            for j in range((6-i if u==2 else u)+1):
                for k in range((6-i if v==2 else v)+1):
                    if max(0,j-2)+max(0,k-2)>=5-i:
                        continue
                    mult=gb(5,i,q)*(1 if u==2 else comb(u,j))*(1 if v==2 else comb(v,k))
                    term(j if u==2 else 0,k if v==2 else 0,
                         times_geom(low(i,j+k),r-i-j-k-top),mult)
        for p,h in product(range(u+1),range(v+1)):
            d=u+v-p-h
            if not d:
                continue
            mult=(1 if u==2 else comb(u,p))*(1 if v==2 else comb(v,h))
            for (j,k),V in full[p,h].items():
                term(p if p<2==u else j,h if h<2==v else k,
                     times_geom(V,d-top),mult)
        full[u,v]={key:tuple(V) for key,V in W.items() if any(V)}
    return full[2,2]

# For P=A t^4+B t^3+C t^2+D t+E, consider the signed Sturm
# remainders U t^2+V t+W, S t+T. Signs at 0 and -infinity depend
# on the entries below. Last constant has the sign of the discriminant:
# V*T*S-U*T^2-W*S^2 = 256 U^2 disc(P).
names=("A","D","E","U","W","S","T","27disc")
degrees=(1,1,1,2,2,4,4,6)
pages=[[] for name in names]
X=np.array([[comb(n,k) for k in range(7)] for n in range(2,39)],dtype=object)
for q in range(2,63):
    coeff=np.zeros((5,7,7),dtype=object)
    for (j,k),P in weights(q).items():
        coeff[:,j,k]=P
    E,D,C,B,A=[X@M@X.T for M in coeff]
    if q==2:
        assert tuple(M[1,2] for M in (E,D,C,B,A))==(37702,6377847,82283791,154410180,24455945)
    U=3*B**2-8*A*C
    V=2*B*C-12*A*D
    W=B*D-16*A*E
    S0=4*A*U*W+3*B*U*V-4*A*V**2-2*C*U**2
    T0=3*B*U*W-4*A*V*W-D*U**2
    assert (S0%A==0).all() and (T0%A==0).all()
    S,T=S0//A,T0//A
    I=C**2-3*B*D+12*A*E
    J=72*A*C*E+9*B*C*D-27*A*D**2-27*B**2*E-2*C**3
    disc27=4*I**3-J**2
    assert 27*(V[1,2]*T[1,2]*S[1,2]-U[1,2]*T[1,2]**2-W[1,2]*S[1,2]**2)==256*U[1,2]**2*disc27[1,2]
    for lst,d,M in zip(pages,degrees,(A,D,E,U,W,S,T,disc27)):
        if q<=2+10*d:
            lst.append(M[:6*d+1,:6*d+1].copy())
    times_geom.cache_clear()

# A flag picks at most 6 points of each uniform block before it is full.
# The q-degree of a PG flag count is at most binom(5,2)=10, by refining
# to a complete flag (or summing the degrees of its Gaussian factors).
# Thus these boxes determine the full multivariate Newton expansions.
def newton(M,axis):
    X=np.moveaxis(M.copy(),axis,0)
    Y=np.empty_like(X)
    for i in range(len(X)):
        Y[i]=X[0]
        if len(X)>1:
            X=X[1:]-X[:-1]
    return np.moveaxis(Y,0,axis)

for name,lst in zip(names,pages):
    M=np.stack(lst)
    for axis in range(3):
        M=newton(M,axis)
    neg=np.argwhere(M<0)
    print(name,"positive",int((M>0).sum()),"negative",len(neg),
          "constant",M[0,0,0],"first negative (q-2,n-2,m-2 orders/value)",
          None if not len(neg) else (neg[0].tolist(),M[tuple(neg[0])]),flush=True)
```
