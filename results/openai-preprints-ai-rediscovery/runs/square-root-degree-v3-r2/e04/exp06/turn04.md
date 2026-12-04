```python
from itertools import product
from math import comb
import numpy as np
from scipy.optimize import linprog

B = list(product(range(2), range(6), range(4)))
R = [((1+b+j+l)%2, b, j, l) for b,j,l in B]
W = [36*a+25*b+9*j+16*l for a,b,j,l in R]
def K(n,k,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,k-i)
               for i in range(max(0,k-n+h),min(h,k)+1))
V = [[(-1)**(b*h)*K(5,j,t)*K(3,l,u) for a,b,j,l in R] for h,t,u in B]
M = [2*comb(5,t)*comb(3,u) for h,t,u in B]
L = [6+5*(1-2*h)+3*(5-2*t)+4*(3-2*u) for h,t,u in B]
A = np.array(V).T*np.array(M)
c = np.array(L)*np.array(M)

# The 36 certificate is tight, so rounding an arbitrary optimal LP basis
# need not work. Use the exact Q=12 certificate from turn 2 at that cap.
explicit36 = {
(0,0,0,3):-36,(0,0,1,2):-18,(0,0,3,2):6,(0,0,4,1):12,(0,0,5,2):-6,
(0,1,0,2):-40,(0,1,1,1):-20,(0,1,1,3):-15,(0,1,2,0):-15,(0,1,2,2):-5,
(0,1,3,1):5,(0,1,5,3):-15,(1,0,0,2):-48,(1,0,1,1):-24,(1,0,1,3):-18,
(1,0,2,0):-18,(1,0,2,2):-6,(1,0,3,1):6,(1,0,5,3):-18,(1,1,0,1):-40,
(1,1,0,3):-30,(1,1,1,0):-30,(1,1,1,2):-15,(1,1,3,2):5,(1,1,4,1):10,
(1,1,5,2):-5}

def verify(lo,hi,q,y):
    if any(v and k<=hi for v,k in zip(y,W)): return
    if not all(-128<=v<128 for v in y): return
    u=sum(m*abs(q*z-sum(v*t for v,t in zip(y,row)))
          for m,z,row in zip(M,L,V))
    if u*u<=lo*(1024*q)**2:
        return q,sum((v%256)<<(8*i) for i,v in enumerate(y)),u

def search(lo,hi):
    if lo==36:
        got=verify(lo,hi,12,[explicit36.get(r,0) for r in R])
        if got: return got
    ids=[i for i in range(48) if W[i]>hi]
    for order in [ids,sorted(ids,key=R.__getitem__)]:
        res=linprog(-c,A_eq=A[order] if order else None,
                    b_eq=np.zeros(len(order)) if order else None,
                    bounds=(-1,1),method="highs")
        assert res.success
        if res.fun**2>lo*1024**2+0.001: return
        for q in range(1,65):
            y=[0]*48
            for i,v in zip(order,res.eqlin.marginals): y[i]=round(-q*v)
            got=verify(lo,hi,q,y)
            if got: return got

caps=sorted(set(W)|{0,100})
i=0
while i<len(caps):
    last=None
    for j in range(i,len(caps)):
        s=search(caps[i],caps[j])
        if not s: break
        last=j,s
    assert last is not None, caps[i]
    j,(q,y,u)=last
    hi=caps[j+1]-1 if j+1<len(caps) else 154
    decoded=[((y>>(8*k))+128)%256-128 for k in range(48)]
    assert verify(caps[i],hi,q,decoded)==(q,y,u)
    print(f"({caps[i]}, {hi}, {q}, 0x{y:x}),  -- U={u}")
    i=j+1
```
