```python
from itertools import product
from fractions import Fraction
import numpy as np
from sympy import Matrix, Rational, Poly, symbols, expand, gcdex

# Test entire integer deformation rays T(t)=tR+E at three checkerboard
# equality examples. Compare the exact eventual polynomials, not a few scales.
seeds = [
    (1742, 26, 402, [[-10,5,8],[14,13,-6],[2,-8,14]]),
    (6846, 42, 978, [[14,15,7],[14,-7,23],[14,-20,-12]]),
    (6944, 42, 992, [[-14,-13,-22],[-14,23,-6],[-14,6,14]])]
cols = np.array([(x,y,z) for x,y,z in product(range(-3,4),repeat=3)
                 if (x-y)%2==0 and z%2==0], dtype=np.int64)

def cof(A):
    return np.stack([np.cross(A[..., :, (i+1)%3], A[..., :, (i+2)%3])
                     for i in range(3)],axis=-1)

def det(A,C):
    return (A[...,0,:]*C[...,0,:]).sum(axis=-1)

def active(A, dual_cof, d, f):
    # For all sufficiently large t the normalized inverse bound is strictly
    # less than K+1, so a label outside this box cannot become a minimizer.
    K = 1 + f*int(np.abs(dual_cof).max())//d
    Z = np.array([v for v in product(range(-K,K+1),repeat=3) if v>(0,0,0)])
    norms = np.abs(Z@A.T).sum(axis=1)
    assert norms.min()==f
    return Z[norms==f]

def strict_certificate(R,E,r,H):
    box = [Matrix(v) for v in product(range(-4,5),range(-3,4),range(-3,4))
           if v>(0,0,0)]
    m = 1
    while True:
        t = r+8*H*m
        S = t*Matrix(R.tolist())+Matrix(E.tolist())
        M = S.copy()
        M[2,:] /= 2
        N = abs(int(M.det()))
        if N<=24:
            m *= 2
            continue
        A = M.adjugate()
        x,y,z = map(int,A[:,0])
        if x or y:
            i,j,g = gcdex(x,y)
            k,l,h = gcdex(g,z)
            assert h==1
            u = Matrix([[i*k,j*k,l]])
        else:
            assert abs(z)==1
            u = Matrix([[0,0,z]])
        w = u*A
        assert w[0]==1
        a,c = int(w[1])%N,int(w[2])%N
        b = c//2
        if b%2:
            b += N//2
        assert N%2==0 and a%2 and not c%2 and not b%2
        B = Matrix([[N,-a,-2*b],[0,1,0],[0,0,2]])
        result = []
        for original, small in [(B,S),(B.adjugate().T,S.adjugate().T)]:
            reduced = small.T.lll(delta=Rational(3,4)).T
            U = original.inv()*reduced
            assert all(x.is_Integer for x in U) and abs(U.det())==1
            norm, lab = min((sum(abs(x) for x in reduced*v),tuple(v)) for v in box)
            result.append((int(norm),U.tolist(),reduced.tolist(),lab))
        f,g = result[0][0],result[1][0]
        if f*g>6*N:
            print("STRICT HIT", "N,a,b", (N,a,b), "B", B.tolist(),
                  "F,U,R,label for each lattice",result,"product",Fraction(f*g,2*N))
            return
        m *= 2

for N,p,q,R0 in seeds:
    R = np.array(R0,dtype=np.int64)
    C = cof(R)
    sign = int(np.sign(det(R,C)))
    d = abs(int(det(R,C)))
    assert d==2*N and p*q==3*d
    Z,W = active(R,C,d,p),active(C,R,d,q)
    total = ties = negative = 0
    orders = np.zeros(3,dtype=np.int64)
    for first in cols:
        E = np.stack((np.broadcast_to(first,(len(cols)**2,3)),
                      np.repeat(cols,len(cols),axis=0),np.tile(cols,(len(cols),1))),axis=2)
        C2 = cof(E)
        C1 = cof(R+E)-C-C2
        # The three minors of the projection to (y,z/2) are quadratics.
        # If their coefficient matrix has determinant H!=0, their common
        # divisor at any integer t divides H (multiply by the adjugate).
        G = np.stack((np.broadcast_to(C[0],C1[:,0].shape),C1[:,0],C2[:,0]),axis=1)//2
        H = np.abs(det(G,cof(G)))
        residue = np.full(len(E),-1,dtype=np.int64)
        for t in range(8):
            T = t*R+E
            mnr = (t*t*G[:,0]+t*G[:,1]+G[:,2])
            D = det(T,t*t*C+t*C1+C2)
            x,y = T[:,0],T[:,1]
            chart = (D%8==4)|np.all((x-y)%4==0,axis=1)|np.all((x+y)%4==0,axis=1)
            ok = (H!=0)&(D%4==0)&chart&(np.gcd.reduce(np.abs(mnr),axis=1)==1)
            residue[(residue<0)&ok] = t
        # Every retained ray consists of actual checkerboard covers along
        # t=residue mod 8H, apart from finitely many singular or small t.
        ok = residue>=0
        E,C1,C2,H,residue = E[ok],C1[ok],C2[ok],H[ok],residue[ok]
        if not len(E):
            continue
        total += len(E)
        p1 = np.full(len(E),10**9,dtype=np.int64)
        for z in Z:
            v,e = R@z,E@z
            p1 = np.minimum(p1,np.where(v==0,np.abs(e),np.sign(v)*e).sum(axis=1))
        q1 = np.full(len(E),10**9,dtype=np.int64)
        q2 = q1.copy()
        for z in W:
            v,e,f = C@z,C1@z,C2@z
            u = np.where(v==0,np.sign(e),np.sign(v))
            l1 = (u*e).sum(axis=1)
            l0 = np.where(u==0,np.abs(f),u*f).sum(axis=1)
            take = (l1<q1)|((l1==q1)&(l0<q2))
            q1[take],q2[take] = l1[take],l0[take]
        gap = np.stack((p*q1+p1*q-3*sign*(E*C).sum(axis=(1,2)),
                        p*q2+p1*q1-3*sign*(R*C2).sum(axis=(1,2)),
                        p1*q2-3*sign*det(E,C2)),axis=1)
        nz = np.any(gap!=0,axis=1)
        firstnz = (gap!=0).argmax(axis=1)
        sgn = gap[np.arange(len(gap)),firstnz]
        if np.any(sgn>0):
            j = int(np.flatnonzero(sgn>0)[0])
            strict_certificate(R,E[j],int(residue[j]),int(H[j]))
            raise SystemExit
        ties += int((~nz).sum())
        negative += int((sgn<0).sum())
        orders += np.bincount(firstnz[nz],minlength=3)
    print("seed N",N,"eligible infinite rays",total,"eventually =3",ties,
          "eventually <3",negative,"first deficit at degree 2,1,0",orders.tolist(),flush=True)

# Give one explicit infinite equality family and certify every scale in it,
# using only polynomial inequalities for the inverse bound and 13 labels.
s = symbols("s",nonnegative=True)
t = 1387+s
R = Matrix(seeds[0][3])
E = Matrix([[0,2,1],[0,0,1],[0,2,0]])
T = t*R+E
C = T.adjugate().T
D = expand(-T.det())
f,g = 26*t,6*(67*t*t+10*t-1)
def nonnegative(h,strict=False):
    a = Poly(h,s)
    assert all(v>=0 for v in a.all_coeffs()) and (not strict or a.eval(0)>0)
nonnegative(D,True)
for A,other,bound in [(T,C,f),(C,T,g)]:
    for c in other:
        for sign in (-1,1):
            nonnegative(2*D+sign*bound*c,True)
    for v in product((-1,0,1),repeat=3):
        if v<=(0,0,0):
            continue
        V = A*Matrix(v)
        support = [1 if a.subs(s,0)>=0 else -1 for a in V]
        nonnegative(sum(h*a for h,a in zip(support,V))-bound)
    assert expand(sum((1 if a.subs(s,0)>=0 else -1)*a for a in A[:,0])-bound)==0
assert expand(f*g-3*D)==0
h = symbols("h")
A = h*R+E
minors = [expand(i/2) for i in A.adjugate().T[0,:]]
assert minors==[67*h*h+10*h-1,h*(1-104*h),h*(14-69*h)]
assert 104*14-69==1387
# For odd multiples h of 1387, the first minor is coprime to h,
# and gcd(1-104h,14-69h) divides 1387. Thus the projection is primitive.
# x+y=0 mod 4 on all columns, and 4 divides N=26h(67h^2+10h-1).
print("equality family columns",A.tolist(),"t=1387(2m+1), m>=0",
      "projection minors",minors,"det abs",D.subs(s,h-1387).factor(),
      "lambda=26t; dual lambda=3/(26t); checked coefficient radii <2 for both")
```
