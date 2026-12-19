```python
import itertools
from fractions import Fraction
import numpy as np

def labels(bounds):
    return np.array([z for z in itertools.product(*(range(-b, b+1) for b in bounds))
                     if any(z)], dtype=np.int64)

def certify(h,a,b,c,s,t):
    B = np.array([[h,a+s,t-b],[h,c+s,t+a-b],[h,s,t]], dtype=np.int64)
    C = np.column_stack([np.cross(B[:,(i+1)%3], B[:,(i+2)%3]) for i in range(3)])
    D = h*(a*(a-b)+b*c)
    assert np.array_equal(B.T @ C, D*np.eye(3,dtype=np.int64))
    def minimum(A, bounds):
        L = labels(bounds)
        vec = L @ A.T
        norms = np.abs(vec).sum(axis=1)
        i = norms.argmin()
        return int(norms[i]), L[i].tolist(), vec[i].tolist()
    P = minimum(B,(7,2,2))
    Q = minimum(C,(1,7,7))
    # Independent exhaustive boxes from z=C^T x/D and w=B^T y/D.
    pb = (np.abs(C).max(axis=0)*P[0]//D).tolist()
    qb = (np.abs(B).max(axis=0)*Q[0]//D).tolist()
    assert minimum(B,pb)[0] == P[0] and minimum(C,qb)[0] == Q[0]
    print("certificate: B(rows), C=det(B)B^-T(rows), det:",B.tolist(),C.tolist(),D)
    print("primal and scaled dual (minimum,label,vector):",P,Q,
          "independent boxes:",pb,qb,"product:",Fraction(P[0]*Q[0],D))

best = strict = None
total = survived = ties = 0
for m in range(1,49):
    a,b,c = 5*m,2*m,2*m
    J = a*(a-b)+b*c
    # Integer points of the untranslated closed triangle. Translation by (s,t)
    # hits h Z^2 precisely when (-s,-t) is one of their residue pairs.
    X,Y = np.mgrid[0:a+1,-b:a-b+1]
    n1,n2 = (a-b)*X-c*Y,b*X+a*Y
    inside = (n1>=0)&(n2>=0)&(n1+n2<=J)
    X,Y = X[inside],Y[inside]
    for h in range(19*m//10+1,3*m+1):
        D = h*J
        mask = np.ones((h,h),dtype=bool)
        mask[-X%h,-Y%h] = False
        S,T = np.nonzero(mask)
        total += h*h
        survived += len(S)
        if not len(S):
            continue
        P = np.full(len(S),3*h,dtype=np.int64)
        for q,r in itertools.product(range(-2,3),repeat=2):
            if (q,r)<=(0,0):
                continue
            x,y = a*q-b*r,c*q+(a-b)*r
            f = S*q+T*r
            k0 = (-sorted((0,x,y))[1]-f)//h
            for k in (k0,k0+1):
                u = h*np.clip(k,-7,7)+f
                P = np.minimum(P,np.abs(u+x)+np.abs(u+y)+np.abs(u))
        # w_1=0: shifts cancel. w_1=-1 is equivalent to w_1=1 by sign.
        d0 = min(h*(abs(u)+abs(v)+abs(u+v))
                 for q,r in itertools.product(range(-7,8),repeat=2) if (q,r)>(0,0)
                 for u,v in [((a-b)*q-c*r,b*q+a*r)])
        Q = np.full(len(S),d0,dtype=np.int64)
        # For w_1=1, h*phi has sum 1 and negative mass at most
        # (d0-J)/(2J) if it can improve d0. Bound q=U.phi, r=V.phi.
        E = a*(d0-J)
        for q,r in itertools.product(range(-7,8),repeat=2):
            if not (-E <= 2*J*h*q <= 2*J*(h-1+a)+E and
                    -2*J*b-E <= 2*J*h*r <= 2*J*(h-1+a-b)+E):
                continue
            u,v = h*q-S,h*r-T
            x,y = (a-b)*u-c*v,b*u+a*v
            Q = np.minimum(Q,np.abs(x)+np.abs(y)+np.abs(J-x-y))
        products = P*Q
        def at(i):
            return (Fraction(int(products[i]),D),
                    (h,a,b,c,int(S[i]),int(T[i])),(int(P[i]),int(Q[i]),D))
        rec = at(products.argmax())
        if best is None or rec[0]>best[0]:
            best = rec
        if rec[0]>3:
            print("COUNTEREXAMPLE:",rec,"tested shifts / survivors:",total,survived)
            certify(*rec[1])
            raise SystemExit
        ties += int((products==3*D).sum())
        below = np.flatnonzero(products<3*D)
        if len(below):
            rec = at(below[products[below].argmax()])
            if strict is None or rec[0]>strict[0]:
                strict = rec
    if m in (1,4,8,16,32,48):
        print("through m:",m,"shifts:",total,"survivors:",survived,
              "surviving ties:",ties,"best:",best,"best strictly below:",strict,flush=True)
if best:
    certify(*best[1])
```
