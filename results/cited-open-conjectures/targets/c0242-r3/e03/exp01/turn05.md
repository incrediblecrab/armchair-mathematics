```python
from math import isqrt, log2
from time import monotonic
from importlib.util import find_spec
from shutil import which
import sympy as sp
from sympy import primerange

print("lattice backends:", {s: bool(find_spec(s)) for s in ("fpylll","flint","gmpy2","numba")},
      "C++:", which("c++"), flush=True)
if find_spec("fpylll"):
    try:
        from fpylll import IntegerMatrix, LLL
    except ImportError:
        IntegerMatrix = None
else:
    IntegerMatrix = None

def reduce_basis(B):
    if IntegerMatrix is not None:
        A = IntegerMatrix.from_matrix(B)
        LLL.reduction(A)
        return [[int(A[i,j]) for j in range(A.ncols)] for i in range(A.nrows)]
    return sp.Matrix(B).lll(delta=sp.Rational(3,4)).tolist()

def lattice(V):
    m=len(V[0][1])
    B=[[int(i==j) for j in range(m)] for i in range(m)]
    det=1
    for p,w in V:
        v=[sum(x*y for x,y in zip(row,w))%p for row in B]
        active=[i for i in range(m) if v[i]]
        if not active: continue
        i=min(active,key=lambda i:sum(x*x for x in B[i]))
        t=pow(v[i],-1,p)
        for j in active:
            if j==i: continue
            c=(v[j]*t+p//2)%p-p//2
            B[j]=[x-c*y for x,y in zip(B[j],B[i])]
        B[i]=[p*x for x in B[i]]
        det*=p
    B=[[int(x) for x in row] for row in reduce_basis(B)]
    assert all(sum(x*y for x,y in zip(row,w))%p==0 for p,w in V for row in B)
    assert abs(int(sp.Matrix(B).det(method="domain-ge")))==det
    return B

def gram(B,O):
    A=B+O; m=len(B); N=len(A)
    G=[[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
    d=[1]; mu=[[0]*m for _ in A]
    for k in range(m):
        pivot=G[k][k]; assert pivot>0
        for i in range(k+1,N): mu[i][k]=G[i][k]
        for i in range(k+1,N):
            for j in range(k+1,i+1):
                u=G[i][j]*pivot-G[i][k]*G[j][k]
                G[i][j]=u//d[-1]
        d.append(pivot)
    return d,mu

class Budget(Exception): pass

def sphere(B,O,limit=450000):
    m=len(B); d,mu=gram(B,O)
    scale=65536
    den=[d[i]*d[i+1] for i in range(m)]
    allout=[]
    for oi,origin in enumerate(O):
        hits=[]; nodes=0; z=[0]*m
        def walk(i,R,a):
            nonlocal nodes
            nodes+=1
            if nodes>limit: raise Budget
            if i<0:
                x=[u+sum(v*row[k] for v,row in zip(z,B) if v) for k,u in enumerate(origin)]
                if max(map(abs,x))<=1: hits.append(tuple(x))
                return
            rad=isqrt(((R+1)*den[i]-1)//scale)
            t=a[i]; q=d[i+1]
            for v in range(-((rad+t)//q),(rad-t)//q+1):
                z[i]=v
                b=a if not v else [a[j]+v*mu[i][j] for j in range(i)]
                walk(i-1,R-scale*(t+q*v)**2//den[i],b)
        try:
            walk(m-1,m*scale,mu[m+oi])
            allout.append((len(hits),nodes,len(set(hits)-{tuple(origin)})))
        except Budget:
            allout.append(("cap",nodes,None))
    return allout

def rows(n,ps,I,sym):
    V=[]
    for p in ps:
        r,h=divmod(n,p)
        b=[1]
        for u in range(h): b.append(-b[-1]*(h-u)*pow(u+1,-1,p)%p)
        j=n%2 if sym else 1-n%2
        w=[]
        for k in I:
            i,u=divmod(k,p)
            a=b[u] if u<=h and i<=r else 0
            if i==1: a*= -r
            if sym and 2*k<n: a*=2
            w.append(a*pow(2*k-n,j,p)%p)
        V.extend(((p,w),(p,[a*pow(2*k-n,2,p)%p for a,k in zip(w,I)])))
    return V

# Look ahead past a large join, but use only the very same end/center congruences.
# Enumerating a ternary coset in the circumscribed ball is exhaustive for that coset.
n=8226; H=n-7789; C=3907
E=sorted(map(int,primerange(7700,7789)),reverse=True)
P=sorted(map(int,primerange(3800,3907)),reverse=True)
print("prefix primes",E,"center primes",P,flush=True)
cases=[]
for i in range(1,7):
    for j in range(4):
        ps=E[:i]+P[:j]
        end=max([H]+[n%p for p in ps])
        cen=min([C]+P[:j])
        I=list(range(H+1,end+1))+list(range(cen,C))
        if len(I)<=56:
            bits=sum(2*log2(p) for p in ps)
            cases.append((len(I),round(bits-2.05*len(I),1),ps,I))
print("batch alternatives (unknowns, estimated bits beyond sphere volume, primes):",
      [(m,d,ps) for m,d,ps,I in cases],flush=True)

choices=sorted((c for c in cases if c[1]>=0),key=lambda c:(c[0],-c[1]))
if not choices: choices=sorted(cases,key=lambda c:-c[1])
m,_,ps,I=choices[0]
print("pilot n",n,"axis D, unknowns",m,"primes",ps,flush=True)
t=monotonic()
B=lattice(rows(n,ps,I,False))
print("basis verified in",round(monotonic()-t,2),"s; row squared norms",
      [sum(x*x for x in row) for row in B],flush=True)
origins=[[0]*m,[int(k<C and k<=max(n%p for p in ps)) for k in I],
         [(1-2*(k%2)) if k<=max(n%p for p in ps) else 0 for k in I]]
for o in origins:
    print("origin values",sorted(set(o)),"(ternary solutions, nodes, non-template)",
          sphere(B,[o]),"elapsed",round(monotonic()-t,2),flush=True)
```
