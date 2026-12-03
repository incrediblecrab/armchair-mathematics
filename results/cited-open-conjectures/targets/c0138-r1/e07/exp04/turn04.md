```python
from itertools import product, permutations
from math import gcd, ceil
from mpmath import iv
import numpy as np

# First archimedean reduction for support {3,109}.
# The large input bound is a bound on exponents, NOT on p or u.
# Keep the implication conditional here; it needs a separate global height bound.
E=(-1,1,0,0,0)
F=(-1,0,1,1,0)
G=(1,1,0,0,0)
H=(1,-1,1,0,1)
gs=(E,F,G,H)

def ev(c,x):
    y=0
    for v in reversed(c):
        y=y*x+v
    return y

def det(m):
    m=[list(x) for x in m]
    sign=prev=1
    for i in range(len(m)-1):
        if not m[i][i]:
            t=next((t for t in range(i+1,len(m)) if m[t][i]),None)
            if t is None: return 0
            m[i],m[t]=m[t],m[i]
            sign=-sign
        v=m[i][i]
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                m[j][k]=(m[j][k]*v-m[j][i]*m[i][k])//prev
        prev=v
    return sign*m[-1][-1]

def norm(c):
    return det([[c[(i-j)%5]*(1 if i>=j else 2) for j in range(5)] for i in range(5)])

iv.dps=50
def embeddings():
    alpha=iv.exp(iv.ln(2)/5)
    return [alpha]+[alpha*iv.exp(2*j*iv.pi*iv.mpc(0,1)/5) for j in (1,2)]

xs=embeddings()
e,f=[[iv.ln(abs(ev(g,x))) for x in xs] for g in (E,F)]
delta=e[0]*f[1]-e[1]*f[0]
assert abs(delta)>0
limits=[iv.exp((abs(s)+abs(t))/2) for s,t in zip(e,f)]
C=[ceil(float(((limits[0]+2*limits[1]+2*limits[2])/(5*xs[0]**j)).b)) for j in range(5)]
inner=[]
for c in product(*(range(-n,n+1) for n in C)):
    if norm(c)!=1: continue
    L=[iv.ln(abs(ev(c,x))) for x in xs[:2]]
    m=(L[0]*f[1]-L[1]*f[0])/delta
    n=(e[0]*L[1]-e[1]*L[0])/delta
    if not (abs(m)>0.5 or abs(n)>0.5):
        inner.append(c)
print("norms",list(map(norm,gs)),"centered log parallelogram coefficient bounds",C,
      "positive unit reps",inner,"det",delta,flush=True)
print("max inverse 2x2 logarithm row sum",
      max(float(((abs(f[0])+abs(f[1]))/abs(delta)).b),
          float(((abs(e[0])+abs(e[1]))/abs(delta)).b)),
      "max absolute generator log",max(float(abs(iv.ln(abs(ev(g,x)))).b) for g in gs for x in xs),flush=True)

# Floating point is only a basis-selection heuristic. Every operation on a
# basis is integral, and the final shortest-vector exclusion is exact.
def reduce_rows(W,U):
    n=len(W)
    shift=max(0,max(abs(x).bit_length() for row in W for x in row)-43)
    V=np.array([[float(x>>shift) for x in row] for row in W])
    i=1
    while i<n:
        _,R=np.linalg.qr(V.T)
        for j in range(i-1,-1,-1):
            t=round(R[j,i]/R[j,j])
            if t:
                V[i]-=t*V[j]
                R[:,i]-=t*R[:,j]
                W[i]=[x-t*y for x,y in zip(W[i],W[j])]
                U[i]=[x-t*y for x,y in zip(U[i],U[j])]
        if R[i,i]**2+R[i-1,i]**2 >= 0.8*R[i-1,i-1]**2:
            i+=1
        else:
            V[[i,i-1]]=V[[i-1,i]]
            W[i],W[i-1]=W[i-1],W[i]
            U[i],U[i-1]=U[i-1],U[i]
            i=max(i-1,1)

def inverse_bound(W):
    # For any nonzero integral combination v of the rows, ||v||inf
    # >= |det W| / max-column-sum(|adj W|).
    n=len(W)
    D=abs(det(W))
    co=max(sum(abs(det([r[:i]+r[i+1:] for h,r in enumerate(W) if h!=j]))
               for i in range(n)) for j in range(n))
    return D,co

Kbits=10240
iv.prec=Kbits+120
X=embeddings()
def angle_bits(g,j):
    y=20*iv.arg(ev(g,X[j]))/(2*iv.pi)*(1<<Kbits)
    a=int(y.a)
    b=int(y.b)
    assert a==b
    return a-1 if a<0 else a

angles=[[angle_bits(g,j) for j in (1,2)] for g in gs]
U=[[int(i==j) for j in range(6)] for i in range(6)]
for h in range(8,Kbits+1,8):
    M=1<<h
    angles_h=[[v>>(Kbits-h) for v in row] for row in angles]
    W=[row[:4]+[row[4+j]*M+sum(row[t]*angles_h[t][j] for t in range(4))
                 for j in range(2)] for row in U]
    reduce_rows(W,U)
    if h in (256,1024,10240):
        D,co=inverse_bound(W)
        assert D==M*M
        bit=(D//co).bit_length()-1
        print("angle lattice precision",h,"certified nonzero vector sup norm >=",f"2^{bit}",
              "beats 5*10^1000",D>5*10**1000*co,flush=True)
```

