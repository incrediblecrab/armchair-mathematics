```python
from fractions import Fraction
from itertools import product
from time import monotonic
import numpy as np
from sympy import Matrix, Rational, gcdex

# N divisible by four: use the chart x=y (mod 4), z=0 (mod 2).
# If (y,z/2) projects onto Z^2, x is determined modulo N by those
# two coordinates. This gives a checkerboard cover with a=-1 (mod 4), b even.
rng = np.random.default_rng(20261204)
def labels(k):
    return np.array([v for v in product(range(-k,k+1),repeat=3)
                     if v > (0,0,0)], dtype=np.int64)
L = [None] + [labels(k) for k in (1,2,3)]

def cof(T):
    return np.stack([np.cross(T[:,(i+1)%3],T[:,(i+2)%3])
                     for i in range(3)],axis=1)

def shortest(T,k):
    return np.abs(L[k] @ T.transpose(0,2,1)).sum(axis=2).min(axis=1)

def certificate(T,p,q):
    S = Matrix(T.tolist())
    M = S.copy()
    M[2,:] /= 2
    N = abs(int(M.det()))
    A = M.adjugate()
    x,y,z = map(int,A[:,0])
    if x or y:
        i,j,g = gcdex(x,y)
        k,l,d = gcdex(g,z)
        assert d == 1
        u = Matrix([[i*k,j*k,l]])
    else:
        u = Matrix([[0,0,z]])
    w = u*A
    assert w[0] == 1
    a,c = int(w[1])%N, int(w[2])%N
    assert N%4==0 and a%4==3 and c%4==0
    b = c//2
    B = Matrix([[N,-a,-2*b],[0,1,0],[0,0,2]])
    U0 = B.inv()*S
    assert abs(U0.det())==1 and all(v.is_Integer for v in U0)
    box = np.array([v for v in product(range(-4,5),range(-3,4),range(-3,4))
                    if v > (0,0,0)],dtype=np.int64)
    print("N,a,b =", (N,a,b), "B =", B.tolist())
    for S,f in [(B,p),(B.adjugate().T,q)]:
        Rt,Ut = S.T.lll_transform(delta=Rational(3,4))
        R,U = Rt.T,Ut.T
        assert S*U==R and abs(U.det())==1
        vv = box @ np.array(R.tolist(),dtype=np.int64).T
        nn = np.abs(vv).sum(axis=1)
        i = int(nn.argmin())
        assert nn[i]==f
        print("U =",U.tolist(),"R =",R.tolist(),"label =",box[i].tolist(),
              "vector =",vv[i].tolist(),"F =",f)
    print("product =",Fraction(p*q,2*N),flush=True)

start = monotonic()
best = Fraction(0)
winner = None
trials = examined = certified = 0
for batch in range(12):
    S,K = 64,48
    center = []
    for _ in range(S):
        N = 4*int(rng.integers(10,1025))
        a = 4*int(rng.integers(N//4))+3
        b = 2*int(rng.integers(N//2))
        B = Matrix([[N,-a,-2*b],[0,1,0],[0,0,2]])
        R = np.array(B.T.lll(delta=Rational(3,4)).T.tolist(),dtype=np.int64)
        center.append(R*max(1,32//int(np.abs(R).max())))
    center = np.stack(center)
    num = np.zeros(S,dtype=np.int64)
    den = np.ones(S,dtype=np.int64)
    rows = np.arange(S)
    for it,step in enumerate([8]*16+[4]*18+[2]*20+[1]*28+[3]*14+[1]*32):
        if it==82:
            # Refine the previous shapes on a finer integer mesh; a rescaled
            # center is not counted unless its perturbed projection is primitive.
            center *= 3
            num[:] = 0
            den[:] = 1
        off = rng.integers(-step,step+1,size=(S,K,3,3),dtype=np.int64)
        mask = rng.integers(0,4,size=(S,K,3,3)) != 0
        mask[:,:K//3] &= (rng.integers(3,size=(S,K//3,1,1)) == np.arange(3)[None,None,None,:])
        off *= mask
        off[:,:,0] *= 4
        off[:,:,0] += off[:,:,1]
        off[:,:,2] *= 2
        T = (center[:,None]+off).reshape(-1,3,3)
        C = cof(T)
        d = np.abs((C[:,0]*T[:,0]).sum(axis=1))
        ok = ((d>48)&(d<9000000)&(np.abs(T).max(axis=(1,2))<=180)
              &(np.gcd.reduce(np.abs(C[:,0])//2,axis=1)==1))
        ii = np.flatnonzero(ok)
        trials += len(T)
        examined += len(ii)
        if not len(ii):
            continue
        p,q = shortest(T[ii],1),shortest(C[ii],1)
        take = p*q*den[ii//K] >= d[ii]*num[ii//K]
        ii,p,q = ii[take],p[take],q[take]
        if not len(ii):
            continue
        cmax = np.abs(C[ii]).max(axis=(1,2))
        tmax = np.abs(T[ii]).max(axis=(1,2))
        for k in (2,3):
            ip = np.flatnonzero(p*cmax >= k*d[ii])
            iq = np.flatnonzero(q*tmax >= k*d[ii])
            if len(ip):
                p[ip] = shortest(T[ii[ip]],k)
            if len(iq):
                q[iq] = shortest(C[ii[iq]],k)
        # Exact coefficient bound from the inverse in both lattices.
        valid = (p*cmax < 4*d[ii]) & (q*tmax < 4*d[ii])
        ii,p,q = ii[valid],p[valid],q[valid]
        certified += len(ii)
        if not len(ii):
            continue
        score = p*q
        if np.any(score > 3*d[ii]):
            j = int(np.flatnonzero(score > 3*d[ii])[0])
            print("STRICT HIT")
            certificate(T[ii[j]],int(p[j]),int(q[j]))
            raise SystemExit
        improve = np.flatnonzero(score*best.denominator > d[ii]*best.numerator)
        for j in improve:
            r = Fraction(int(score[j]),int(d[ii[j]]))
            if r>best:
                best = r
                winner = T[ii[j]].copy(),int(p[j]),int(q[j])
        n = np.zeros(S*K,dtype=np.int64)
        v = np.ones(S*K,dtype=np.int64)
        n[ii], v[ii] = score,d[ii]
        n,v = n.reshape(S,K),v.reshape(S,K)
        pick = np.zeros(S,dtype=np.int64)
        for j in range(1,K):
            better = n[:,j]*v[rows,pick] > n[rows,pick]*v[:,j]
            pick[better] = j
        take = (n[rows,pick]>0)&(n[rows,pick]*den >= num*v[rows,pick])
        center[take] = T[(rows*K+pick)[take]]
        num[take],den[take] = n[rows,pick][take],v[rows,pick][take]
        if monotonic()-start > 225:
            break
    print("batch",batch+1,"sweeps",it+1,"last states >=2.99:",int((100*num>=299*den).sum()),
          "last states =3:",int((num==3*den).sum()),"cumulative best",str(best),flush=True)
    if monotonic()-start > 225:
        break
print("proposals",trials,"eligible",examined,"competitive proposals certified",certified)
if winner is not None:
    certificate(*winner)
```
