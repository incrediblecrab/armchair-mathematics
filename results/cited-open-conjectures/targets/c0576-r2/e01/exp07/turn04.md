```python
from itertools import permutations
from functools import reduce
from math import gcd
import numpy as np
import sympy as sp

# Close the m=0 face of the same family. Set y=a-w, n=w-3u, h=s-u.
# Coordinates below are (y,n,u,v,h,t,z,p), with p homogenizing 1.
y,n,u,v,h,t,z,p = np.eye(8,dtype=np.int64)
w=3*u+n
a=y+w
s=u+h
rows=[t-2*v,z-2*v,h-v,s-3*v,a-7*t,a-7*z,
      y+n+6*v-3*h-2*t-2*z,y-5*h,2*y-5*t,2*y-5*z]
# Remaining interval rows are implied by these and the orthant.
terms=[(1,a-p,a-2*p,a-3*p)]
for mult,b in [(1,w),(35,s),(35,t),(35,z)]:
    terms.append((-mult,b,b-p,b-2*p))
for mult,c,k,B in [(7,u,6,w+5*s),(35,v,7,3*s+2*t+2*z)]:
    terms.extend([(-3*mult,c,c-p,a-B+(2*k-3)*p),
                  (-2*mult*(k-1),c,c-p,c-2*p)])
G=np.zeros((8,8,8),dtype=np.int64)
for coef,x1,x2,x3 in terms:
    for A,B,C in permutations((x1,x2,x3)):
        G+=coef*np.einsum("i,j,k->ijk",A,B,C)

def dot(r,q):
    return sum(i*j for i,j in zip(r,q))
def rays(ineq):
    R={tuple(int(i==j) for j in range(8)):255^(1<<i) for i in range(8)}
    for j,row in enumerate(ineq,8):
        row=tuple(map(int,row))
        val={r:dot(row,r) for r in R}
        pos=[r for r in R if val[r]>0]
        neg=[r for r in R if val[r]<0]
        out={r:f|((1<<j) if val[r]==0 else 0)
             for r,f in R.items() if val[r]>=0}
        for x in pos:
            for b in neg:
                common=R[x]&R[b]
                if common.bit_count()<6 or any(
                    r!=x and r!=b and f&common==common for r,f in R.items()):
                    continue
                q=tuple(-val[b]*i+val[x]*k for i,k in zip(x,b))
                g=reduce(gcd,q)
                out[tuple(i//g for i in q)]=common|(1<<j)
        R=out
    return np.array(sorted(R),dtype=np.int64)

stop=None
for K in [3,4,5,7,10,14,21,28,42]:
    R=rays(rows+[y-K*p])
    cap=np.maximum(1,R.max(axis=0)).astype(object)
    bound=int((cap @ abs(G).astype(object).reshape(8,64)).reshape(8,8) @ cap @ cap)
    U=R.astype(object) if bound>=2**63 else R
    H=G.astype(object) if bound>=2**63 else G
    neg=zer=0
    low=None
    for i,r in enumerate(U):
        T=U[i:]
        M=(T @ (r @ H.reshape(8,64)).reshape(8,8)) @ T.T
        vals=M[np.triu_indices(len(T))]
        neg+=int((vals<0).sum())
        zer+=int((vals==0).sum())
        low=int(vals.min()) if low is None else min(low,int(vals.min()))
    N=len(R)
    print("m=0, y>=",K,"rays/triples/negative/zero/min/bound",
          N,N*(N+1)*(N+2)//6,neg,zer,low,bound,flush=True)
    if not neg:
        stop=K
        break

# For fixed y,h,t,z,v the polynomial is quadratic in u,n.
def f(b):
    return b*(b-1)*(b-2)
def six(A,M,U,V,W,S,T,Z,P=1):
    def F(b):
        return b*(b-P)*(b-2*P)
    ans=F(A-P)-F(W)-F(5*M)-35*(F(S)+F(T)+F(Z))
    for j,c,k,B in [(7,U,6,W+5*S),(5,2*M,8,5*M+7*T),(35,V,7,3*S+2*T+2*Z)]:
        ans-=j*(3*c*(c-P)*(A-B+(2*k-3)*P)+2*(k-1)*F(c))
    return ans
Y,N,U,V,H,T,Z,M=sp.symbols("y n u v h t z m")
W=3*U+N
pol=six(Y+W,0,U,V,W,U+H,T,Z)
print("degree in (u,n):",sp.Poly(pol,U,N).total_degree())
print("V on y=0,m=0:",sp.expand(six(W,0,U,0,W,U,0,0,0)))
print("V on a=5m,m>0:",sp.expand(six(5*M,M,0,0,0,0,2*M,0,0)))
for X in [1,2]:
    print("positive m, a-5m =",X,"signed Euler polynomials (w,Q):",
          [(b,sp.factor(six(5*M+X,M,0,0,b,0,2*M,0)/6)) for b in range(X+1)])

for Y in range(1,stop or 16):
    rays1=orth2=bad=0
    mins=[None,None]
    example=None
    for H in range(Y//5+1):
        for T in range(2*Y//5+1):
            for Z in range(2*Y//5+1):
                for V in range(min(T//2,Z//2,H)+1):
                    u0=max(0,3*V-H)
                    n0=max(0,3*H+2*T+2*Z-Y-6*V)
                    ub=max(u0,(7*max(T,Z)-Y-n0+2)//3)
                    def Q(i,j):
                        W=3*i+j
                        q=six(Y+W,0,i,V,W,i+H,T,Z)
                        assert q%6==0
                        return q//6
                    for i in range(u0,ub+1):
                        j=max(n0,7*max(T,Z)-Y-3*i)
                        A,B,C=[Q(i,j+d) for d in range(3)]
                        test=[A,B-A,C-2*B+A]
                        kind=int(i==ub)
                        if kind:
                            D,E=Q(i+1,j),Q(i+2,j)
                            test.extend([D-A,E-2*D+A,Q(i+1,j+1)-D-B+A])
                            orth2+=1
                        else:
                            rays1+=1
                        if min(test)<0:
                            bad+=1
                            if example is None:
                                example=(H,T,Z,V,i,j,test)
                        mins[kind]=test if mins[kind] is None else list(map(min,zip(mins[kind],test)))
    print("y",Y,"one/two-parameter tails",rays1,orth2,"minimum differences",
          mins,"uncertified",bad,"example",example,flush=True)
```
