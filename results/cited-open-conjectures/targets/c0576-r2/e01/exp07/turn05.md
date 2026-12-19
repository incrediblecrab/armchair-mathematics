```python
from itertools import permutations
from functools import reduce
from math import gcd
from fractions import Fraction
import numpy as np
import sympy as S

# Distinguish zeros from positive values on both previously certified cones.
# Independently use O(-D), not O(K+D): adding jE over a plane-point
# adds chi(O_P2(-j)); over a line it adds
# -(j-1)*(1-a+B+j*(1-k)) for j>=2.
def tensor(a,m,u,v,w,s,t,z,p):
    terms=[(1,a-p,a-2*p,a-3*p)]
    for n,b in [(1,w),(1,5*m),(35,s),(35,t),(35,z)]:
        terms.append((-n,b,b-p,b-2*p))
    for n,c,k,B in [(7,u,6,w+5*s),(5,2*m,8,5*m+7*t),(35,v,7,3*s+2*t+2*z)]:
        terms += [(3*n,c,c-p,p-a+B),(-2*n*(k-1),c+p,c,c-p)]
    d=len(p)
    G=np.zeros((d,d,d),dtype=np.int64)
    for n,x,y,b in terms:
        for i,j,k in permutations((x,y,b)):
            G+=n*np.einsum("i,j,k->ijk",i,j,k)
    return G

def rays(rows):
    d=len(rows[0])
    R={tuple(int(i==j) for j in range(d)):((1<<d)-1)^(1<<i) for i in range(d)}
    for j,row in enumerate(rows,d):
        row=list(map(int,row))
        v={r:sum(b*x for b,x in zip(row,r)) for r in R}
        pos=[r for r in R if v[r]>0]
        neg=[r for r in R if v[r]<0]
        O={r:f|((1<<j) if not v[r] else 0) for r,f in R.items() if v[r]>=0}
        for b in pos:
            for c in neg:
                f=R[b]&R[c]
                if f.bit_count()<d-2 or any(r!=b and r!=c and g&f==f for r,g in R.items()):
                    continue
                q=tuple(v[b]*y-v[c]*x for x,y in zip(b,c))
                h=reduce(gcd,q)
                O[tuple(x//h for x in q)]=f|(1<<j)
        R=O
    return np.array(sorted(R),dtype=np.int64)

def test(label,rows,G):
    R=rays(rows)
    d=R.shape[1]
    cap=np.maximum(1,R.max(axis=0)).astype(object)
    bound=int((cap @ abs(G).astype(object).reshape(d,d*d)).reshape(d,d) @ cap @ cap)
    assert bound<2**63 and 36*int(cap[-1])**3<2**63
    low=None
    neg=zero=positive_p_zeros=0
    for i,r in enumerate(R):
        T=R[i:]
        mat=(T @ (r @ G.reshape(d,d*d)).reshape(d,d)) @ T.T
        idx=np.triu_indices(len(T))
        nums=mat[idx]
        dens=(36*r[-1]*T[:,-1,None]*T[None,:,-1])[idx]
        neg+=int((nums<0).sum())
        zero+=int((nums==0).sum())
        positive_p_zeros+=int(((nums==0)&(dens>0)).sum())
        ok=dens>0
        for num,den in zip(nums[ok].tolist(),dens[ok].tolist()):
            if low is None or num*low.denominator<den*low.numerator:
                low=Fraction(num,den)
    print(label,"rays",len(R),"negative/zero/all-positive-p zeros",
          (neg,zero,positive_p_zeros),"exact uniform Q lower bound",low,flush=True)

a,m,u,v,w,s,t,z,p=np.eye(9,dtype=np.int64)
rows=[t-2*m-v,w-3*u,s-u-v,s-3*v,z-2*v,t-2*v,v,u,m,
      a-5*m-7*z,a+6*v-3*s-2*t-2*z,a+5*u-w-5*s,a+9*m-7*t,
      2*a-2*w-5*t,2*a-2*w-5*z,3*a-15*m-7*s,m-p,a-5*m-3*p]
test("m>=1,x>=3",rows,tensor(a,m,u,v,w,s,t,z,p))
y,n,u,v,h,t,z,p=np.eye(8,dtype=np.int64)
w=3*u+n
a=y+w
s=u+h
rows=[t-2*v,z-2*v,h-v,s-3*v,a-7*t,a-7*z,
      y+n+6*v-3*h-2*t-2*z,y-5*h,2*y-5*t,2*y-5*z,y-7*p]
test("m=0,y>=7",rows,tensor(a,0*p,u,v,w,s,t,z,p))

a,m,u,v,w,s,t,z,x,n,y=S.symbols("a m u v w s t z x n y")
def poly(a,m,u,v,w,s,t,z,p):
    F=lambda b:b*(b-p)*(b-2*p)
    val=F(a-p)-F(w)-F(5*m)-35*(F(s)+F(t)+F(z))
    for N,c,k,B in [(7,u,6,w+5*s),(5,2*m,8,5*m+7*t),(35,v,7,3*s+2*t+2*z)]:
        val+=N*(3*c*(c-p)*(p-a+B)-2*(k-1)*(c+p)*c*(c-p))
    return S.expand(val)
print("V(a=5m+x,u=v=s=z=0,t=2m):",poly(5*m+x,m,0,0,w,0,2*m,0,0))
for i in [0,1,2]:
    print("x =",i,"Q values for w=0..x:",
          [S.factor(poly(5*m+i,m,0,0,j,0,2*m,0,1)/6) for j in range(i+1)])
# For 1<=y<=3 we have h=v=0 and t,z<=1, hence neither affects Q.
for i in [1,2,3]:
    q=poly(w+i,0,u,0,w,u,0,0,1)/6
    expect=[0,(w*(w-1)-7*u*(u-1))/2,w**2-7*u*(u-1)][i-1]
    assert S.expand(q-expect)==0
    print("m=0, y =",i,"Q in u,n:",S.expand(q.subs(w,3*u+n)))
```
