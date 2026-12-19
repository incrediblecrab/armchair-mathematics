```python
from itertools import permutations
from functools import reduce
from math import gcd
import numpy as np

a,m,u,v,w,s,t,z,p = np.eye(9,dtype=np.int64)
rows = [t-2*m-v,w-3*u,s-u-v,s-3*v,z-2*v,t-2*v,v,u,m,
        a-5*m-7*z,a+6*v-3*s-2*t-2*z,a+5*u-w-5*s,a+9*m-7*t,
        2*a-2*w-5*t,2*a-2*w-5*z,3*a-15*m-7*s]
terms = [(1,a-p,a-2*p,a-3*p)]
for n,b in [(1,w),(1,5*m),(35,s),(35,t),(35,z)]:
    terms.append((-n,b,b-p,b-2*p))
for n,c,k,B in [(7,u,6,w+5*s),(5,2*m,8,5*m+7*t),(35,v,7,3*s+2*t+2*z)]:
    terms.extend([(-3*n,c,c-p,a-B+(2*k-3)*p),
                  (-2*n*(k-1),c,c-p,c-2*p)])
G = np.zeros((9,9,9),dtype=np.int64)
for n,x,y,b in terms:
    for X,Y,Z in permutations([x,y,b]):
        G += n*np.einsum("i,j,k->ijk", X,Y,Z)

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))
def rays(ineq):
    R = {tuple(int(i==j) for j in range(9)):511^(1<<i) for i in range(9)}
    for j,row in enumerate(ineq,9):
        row = tuple(map(int,row))
        val = {r:dot(row,r) for r in R}
        pos = [r for r in R if val[r]>0]
        neg = [r for r in R if val[r]<0]
        out = {r:f|((1<<j) if val[r]==0 else 0)
               for r,f in R.items() if val[r]>=0}
        for x in pos:
            for y in neg:
                common = R[x]&R[y]
                if common.bit_count()<7 or any(
                    r!=x and r!=y and f&common==common for r,f in R.items()):
                    continue
                q = tuple(-val[y]*i+val[x]*k for i,k in zip(x,y))
                g = reduce(gcd,q)
                out[tuple(i//g for i in q)] = common|(1<<j)
        R=out
    return np.array(sorted(R),dtype=np.int64)

stop = None
for K in [2,3,4,7,14,28,56,112]:
    R = rays(rows+[m-p,a-5*m-K*p])
    cap = np.maximum(1,R.max(axis=0)).astype(object)
    bound = int((cap @ abs(G).astype(object).reshape(9,81)).reshape(9,9) @ cap @ cap)
    U = R.astype(object) if bound>=2**63 else R
    H = G.astype(object) if bound>=2**63 else G
    neg=zer=0
    worst=0
    example=None
    for i,r in enumerate(U):
        T=U[i:]
        M=(T @ (r @ H.reshape(9,81)).reshape(9,9)) @ T.T
        vals=M[np.triu_indices(len(T))]
        neg+=int((vals<0).sum())
        zer+=int((vals==0).sum())
        if int(M.min())<worst:
            worst=int(M.min())
            j,k=np.unravel_index(M.argmin(),M.shape)
            example=[q.tolist() for q in (r,T[j],T[k])]
    N=len(R)
    print("x >= %dp:"%K,"rays",N,"triples",N*(N+1)*(N+2)//6,
          "negative",neg,"zero",zer,"min",worst,"bound",bound,flush=True)
    if not neg:
        stop=K
        break
    if K in (4,28,112):
        print("worst triple",example,flush=True)

# x=a-5m, T=t-2m. For fixed (x,T,u,v,w,s,z), the nef integers
# m>=1 form a half-line. Certify the signed Euler polynomial on it by
# its forward differences at the least feasible m (degree <=2).
limit=min(stop or 9,30)
def six(A,M,U,V,W,S,T,Z):
    def f(j):
        return j*(j-1)*(j-2)
    q=f(A-1)-f(W)-f(5*M)-35*(f(S)+f(T)+f(Z))
    for n,c,k,B in [(7,U,6,W+5*S),(5,2*M,8,5*M+7*T),(35,V,7,3*S+2*T+2*Z)]:
        q-=n*(3*c*(c-1)*(A-B+2*k-3)+2*(k-1)*f(c))
    return q
def ceildiv(j,k):
    return -((-j)//k)
for x in range(1,limit):
    count=bad=0
    mins=None
    example=None
    for T in range(x//7+1):
        for Z in range(x//7+1):
            for V in range(min(T,Z//2)+1):
                for W in range((2*x-5*T)//2+1):
                    for U in range(W//3+1):
                        for S in range(max(U+V,3*V),3*x//7+1):
                            M0=max(1,ceildiv(2*V-T,2),3*S+2*T+2*Z-x-6*V,
                                   ceildiv(W+5*S-x-5*U,5),ceildiv(2*W+5*Z-2*x,10))
                            vals=[six(5*j+x,j,U,V,W,S,2*j+T,Z)
                                  for j in range(M0,M0+4)]
                            assert all(q%6==0 for q in vals)
                            A,B,C,D=(q//6 for q in vals)
                            assert D-3*C+3*B-A==0
                            dif=(A,B-A,C-2*B+A)
                            mins=dif if mins is None else tuple(map(min,zip(mins,dif)))
                            count+=1
                            if min(dif)<0:
                                bad+=1
                                if example is None:
                                    example=(T,Z,V,W,U,S,M0,dif)
    print("slice",x,"half-lines",count,"minimum differences",mins,
          "uncertified",bad,"example",example,flush=True)
```
