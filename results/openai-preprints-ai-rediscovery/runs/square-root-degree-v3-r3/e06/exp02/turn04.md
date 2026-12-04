```python
# Extend the same two-type test from the denominator-16 grid to the
# entire bias triangle. All interval enclosures and comparisons are exact.
from itertools import product, combinations
from math import comb, lcm
from collections import Counter
import sympy as sp
import numpy as np

T = [(0,1,3),(0,1,5),(0,2,3),(0,2,4),(0,4,5),
     (1,2,4),(1,2,5),(1,3,4),(2,3,5),(3,4,5)]
def rotate(x): return x[1:5]+x[:1]+x[5:]
def swap(x): return (x[5],x[1],x[3],x[2],x[4],x[0])
for g in (rotate,swap):
    pi=g(tuple(range(6)))
    assert {tuple(sorted(pi[i] for i in t)) for t in T}==set(T)

seen=set()
reps=[]
for x in product(range(6),repeat=6):
    if x in seen: continue
    reps.append(x)
    stack=[x]
    seen.add(x)
    while stack:
        y=stack.pop()
        for z in (rotate(y),swap(y),tuple(i^1 for i in y)):
            if z not in seen:
                seen.add(z)
                stack.append(z)
I=np.array(reps)
print('placement orbits',len(I),flush=True)

# Normalized coordinates t=2q and u=p/q both belong to (0,1].
# In sign coordinates the response is (sum_T z_i z_j z_k - sum_i z_i)/4.
def samples(d):
    t=np.arange(d+1)[:,None]
    u=np.arange(d+1)[None,:]
    one=np.ones((d+1,d+1),dtype=np.int64)
    A=one-t*u
    B=one-t
    X=np.stack([one,-one,A,-A,B,-B])[I]
    F=-X.sum(axis=1)
    G=-np.ones_like(X)
    for i,j,k in T:
        F+=X[:,i]*X[:,j]*X[:,k]
        G[:,i]+=X[:,j]*X[:,k]
        G[:,j]+=X[:,k]*X[:,i]
        G[:,k]+=X[:,i]*X[:,j]
    return np.stack((F-4*A,F+4*A,F-4*B,F+4*B),axis=1),G

def coeff(V,d):
    B=sp.Matrix([[comb(d,k)*s**k*(1-s)**(d-k) for k in range(d+1)]
                 for s in range(d+1)]).inv()
    den=lcm(*(int(v.q) for v in B))
    M=np.array(B*den,dtype=np.int64)
    return M@V@M.T, den**2

E,_=coeff(samples(3)[0],3)
D,scale=coeff(samples(2)[1],2)
S=4*scale
E=E.reshape(-1,4,4)
D=np.repeat(D,4,axis=0)
I=np.repeat(I,4,axis=0)
o=np.tile([0,0,1,1],len(reps))

def halves(d):
    L=np.array([[comb(i,j)*2**(d-i) if j<=i else 0
                 for j in range(d+1)] for i in range(d+1)],dtype=np.int64)
    return L,L[::-1,::-1].copy()
H3,H2=halves(3),halves(2)

# A positive weight vector (1,y) certifies both rows at once.
# Test for such a vector for the rational growth cap 173/100 < sqrt(3).
def fits(A,B,O,s):
    cap=173*s
    lo,ld=0,1
    hi,hd=1,0
    for a,b,ot in zip(A.tolist(),B.tolist(),O.tolist()):
        a,b=100*int(a),100*int(b)
        if ot==0:
            if cap<a or (cap==a and b): return False
            if b and (hd==0 or (cap-a)*hd<hi*b):
                hi,hd=cap-a,b
        else:
            if cap<b or (cap==b and a): return False
            if cap>b and a*ld>lo*(cap-b):
                lo,ld=a,cap-b
    return hd==0 or lo*hd<=hi*ld

passed=Counter()
failed=[]
def visit(e,d,i,ot,s,h,x,y):
    # The box is half-open on the left in each coordinate. If all
    # coefficients have one weak sign and the top-right coefficient has
    # strict sign, the top-right Bernstein basis term excludes a zero.
    keep=((e.min(axis=(-1,-2))<0)&(e.max(axis=(-1,-2))>0))|(e[:,-1,-1]==0)
    e,d,i,ot=e[keep],d[keep],i[keep],ot[keep]
    M=np.abs(d).max(axis=(-1,-2))
    A=(M*((i==2)|(i==3))).sum(axis=1)
    B=(M*(i>=4)).sum(axis=1)
    if fits(A,B,ot,s):
        passed[h]+=1
        return
    if h==15:
        failed.append((h,x,y,len(e)))
        return
    for R,Z in ((e,6),(d,4)):
        if R.dtype!=object:
            assert int(np.abs(R).max())*2**Z < 2**63
    for a,b in product(range(2),repeat=2):
        ee=H3[a]@e@H3[b].T
        dd=H2[a]@d@H2[b].T
        if h==5: ee,dd=ee.astype(object),dd.astype(object)
        visit(ee,dd,i,ot,s*16,h+1,2*x+a,2*y+b)
        if failed: return

visit(E,D,I,o,S,0,0,0)
print('certified leaves by depth',sorted(passed.items()))
if failed:
    h,x,y,k=failed[0]
    print('first unresolved box (t,u) lower corner numerators and denominator:',
          x,y,2**h,'surviving oriented rows',k)
else:
    from fractions import Fraction
    assert sum(Fraction(c,4**h) for h,c in passed.items())==1
    print('Certified simultaneous two-row bound 173/100 over ALL real bias pairs.')
```
