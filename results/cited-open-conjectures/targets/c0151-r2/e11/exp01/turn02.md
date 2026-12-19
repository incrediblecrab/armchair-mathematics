```python
from itertools import combinations
from fractions import Fraction as F
import numpy as np
import sympy as sp

mask = 0x7e51ddb5f779f6
pairs = list(combinations(range(11), 2))
A = np.zeros((11,11), dtype=np.int64)
for b,(i,j) in enumerate(pairs):
    A[i,j] = A[j,i] = (mask >> b) & 1
I = np.eye(11, dtype=np.int64)
J = np.ones_like(A)
H = J-I-A
holes = [(i,j) for i,j in pairs if H[i,j]]
print("complement edges:",holes)
print("complement degrees:",H.sum(1).tolist())
assert not np.any((H@H)*H)

W = [100,45,100,55,55,209,209,1,1,1,1]
n = sum(W)
m = sum(W[i]*W[j] for i,j in pairs if A[i,j])
delta = F(2*m,n*n)
need = delta/(delta-F(9,16))
print("n,m,delta, strict threshold on k:",n,m,delta,need)

# A short dual certificate: 2ab J + (bH-aI)^2 is a Gram matrix
# supported on the diagonal and A, by triangle-freeness of H.
forms = []
for a in range(1,11):
    for b in range(1,11):
        if F(a,b).numerator != a:
            continue
        T = b*H-a*I
        Z = 2*a*b*J+T@T
        assert np.all(Z*H == 0)
        xs = [np.ones(11,dtype=np.int64)]
        D = np.diag(Z).astype(float)
        e,R = np.linalg.eigh(Z/np.sqrt(D[:,None]*D[None,:]))
        v = abs(R[:,-1])/np.sqrt(D)
        for low in range(1,11):
            xs.append(np.rint(low*v/v.min()).astype(np.int64))
        for x in xs:
            B = x[:,None]*Z*x[None,:]
            k = F(int(B.sum()),int(B.trace()))
            if k>need:
                forms.append(((int(x.max()),a+b,a,b),tuple(x.tolist()),k))
if forms:
    key,x,klo = min(forms)
    print("short Gram cert: a,b,x, exact lower k:",key[2],key[3],x,klo)
else:
    Z = np.eye(11)/11
    U = np.zeros_like(Z)
    for it in range(3000):
        X = (I+A)*(Z-U+0.12)
        X += I*((1-X.trace())/11)
        e,R = np.linalg.eigh(X+U)
        Z = (R*e.clip(0))@R.T
        U += X-Z
    for d in range(1,1001):
        B = np.rint(X*d).astype(np.int64)
        B += I*max(0,int(np.ceil(1.e-7-np.linalg.eigvalsh(B)[0])))
        klo = F(int(B.sum()),int(B.trace()))
        if klo>need:
            B = sp.Matrix(B.tolist())
            minors = [B[:i,:i].det() for i in range(1,12)]
            if min(minors)>0:
                print("integer dual matrix:",B.tolist(),"k >=",klo,"leading minors:",minors)
                break
    else:
        raise AssertionError("no dual cert")
print("exact lower excess of density screen:",(1-1/klo)*delta-F(9,16))

# Also construct a feasible rational Q, not just a lower bound against all Q.
kupper = F(24,5)
Z = np.zeros((11,11))
U = Z.copy()
for it in range(8000):
    X = H*(Z-U)+(float(kupper)-1)*I-A
    e,R = np.linalg.eigh(X+U)
    Z = (R*np.maximum(e,.018))@R.T
    U += X-Z
    if it%20==0 and np.linalg.eigvalsh(X)[0]>.014:
        break
for d in (5,10,15,20,25,40,50,75,100,200,500,1000):
    B = sp.Matrix(np.rint(d*X).astype(int).tolist())
    assert B==B.T and all(B[i,i]==d*(kupper-1) for i in range(11))
    assert all(B[i,j]==-d for i,j in pairs if A[i,j])
    minors = [B[:i,:i].det(method="bareiss") for i in range(1,12)]
    if min(minors)>0:
        print("rational Q=(B/d+J)/k: k,d, B on complement in listed order:",
              kupper,d,[B[i,j] for i,j in holes])
        print("B leading principal minors:",minors)
        break
else:
    raise AssertionError("no rational primal")

# Cover all four-labelings, even when individual bags are split.
# Choose one uniformly random representative per core bag independently.
# Every resulting core coloring has a monochromatic edge; the weighted
# expected sum of monochromatic core-edge weights is exactly f_core.
order = [0,2,4,1,3,5,6]
for i,j in combinations(range(7),2):
    assert A[order[i],order[j]] == int(j>=5 or j-i in (1,4))
emin = min(W[i]*W[j] for i,j in combinations(order,2) if A[i,j])
print("all labelings: f >=",emin,"and h-5f <= 3n^2/8-m-4f <=",
      F(3*n*n,8)-m-4*emin)

P = (sp.Matrix(A.tolist())*sp.diag(*W)).charpoly().as_poly()
coeff = [sp.sign(v) for v in P.all_coeffs() if v]
changes = sum(a!=b for a,b in zip(coeff,coeff[1:]))
scale = 10**6
isol = []
for (a,b),mult in P.intervals(eps=sp.Rational(1,10**11)):
    if b<=0:
        continue
    l,r = sp.floor(a*scale),sp.ceiling(b*scale)
    u,v = sp.Rational(l,scale),sp.Rational(r,scale)
    assert r==l+1 and mult==1 and P.eval(u)*P.eval(v)<0
    isol.append((l,r))
assert changes==len(isol)==4
lo = sum(sp.Rational(l,scale)**2 for l,r in isol)
hi = sum(sp.Rational(r,scale)**2 for l,r in isol)
target = sp.Rational(9,16)*n*n
print("positive sign changes:",changes,"positive brackets (numerators / 10^6):",isol)
print("exact deficit bracket:",target-hi,target-lo)
print("integer deficit bracket:",sp.floor(target-hi),sp.ceiling(target-lo))
```
