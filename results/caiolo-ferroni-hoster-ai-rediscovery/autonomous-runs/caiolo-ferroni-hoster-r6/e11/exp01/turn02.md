```python
from math import comb, gcd
from functools import cache
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def block(p,f,m,l):
    for i,x in enumerate(f):
        for j in range(i,i+l):
            p[j] += m*x

@cache
def B(i):
    if i == 0: return (1,)
    p = [0]*(i+1)
    for j in range(i):
        e=i-j
        block(p,B(j),(-1)**(e+1)*C(i,j),e+1)
    return tuple(p)

@cache
def A(c,j):
    if c==1: return B(j)
    h=c-1+j
    p=[0]*(h+1)
    for a in range(c-1):
        for b in range(j+1):
            e=h-a-b
            block(p,B(a+b),(-1)**(e+1)*C(c,a)*C(j,b),e+1)
    for b in range(j):
        e=j-b
        block(p,A(c,b),(-1)**(e+1)*C(j,b),e+1)
    return tuple(p)

@cache
def single(r,n,c):
    p=[0]*r
    for i in range(r):
        e=r-i
        v=C(n,i)
        if c: v-=c*C(n-c,i-c+1)+C(n-c,i-c)
        block(p,B(i),(-1)**(e+1)*v,e)
        if c and i>=c-1:
            j=i-c+1
            block(p,A(c,j),(-1)**(e+1)*C(n-c,j),e)
    g=[]
    for j in range((r-1)//2+1):
        v=p[j]; g.append(v)
        for i in range(r-2*j):
            p[i+j]-=v*C(r-1-2*j,i)
    assert not any(p)
    return tuple(g)

@cache
def pack(n,h,I):
    # Upper bound for distinct h-sets with pairwise intersection <= I.
    if h>n: return 0
    if I<0 or 2*h-n>I: return 1
    if h<=I: return C(n,h)
    bounds=[C(n,I+1)//C(h,I+1)]
    if h>0: bounds.append(n*pack(n-1,h-1,I-1)//h)
    if n>h: bounds.append(n*pack(n-1,h,I)//(n-h))
    if h*h>n*I: bounds.append(n*(h-I)//(h*h-n*I))
    return min(bounds)

def model(r,k,a,G,D):
    # Condition on an actual smallest circuit of size a. Other circuits
    # have sizes d>=max(a,r+2-a), hence dual hyperplanes of sizes n-d.
    n=r+k; H=n-a; I=k-2
    pairs=[(d,t) for d in range(max(a,r+2-a),r+1)
           for t in range(max(0,n-a-d),min(I,H,n-d)+1)]
    # t = intersection of the other hyperplane with the distinguished one.
    rows=[]; rhs=[]
    def add(row,b):
        if any(row):
            rows.append(tuple(row)); rhs.append(b)
        else: assert b>=0
    for s in range(k):
        add([C(t,s)*C(n-d-t,k-1-s) for d,t in pairs],
            C(H,s)*C(a,k-1-s) - (C(H,k-1) if s==k-1 else 0))
    for h in range(k,H+1):
        for j in range(k-1):
            # In each j-star trim large hyperplanes to size h, retaining
            # the fixed j-set. Then use the constant-weight packing bound.
            add([C(n-d,j) if n-d>=h else 0 for d,t in pairs],
                C(n,j)*pack(n-j,h-j,I-j)-C(H,j))
    # Every rank-r matroid dominates Boolean Gamma coefficientwise:
    # simplify, then use Theorem 6.6 to delete down to a basis.
    boolean=single(r,r,0)
    for j in range(len(G)):
        add([-D[d][j] for d,t in pairs],G[j]+D[a][j]-boolean[j])
    # Exact per-variable bounds also control rational dual rounding errors.
    ub=[pack(n,n-d,I) for d,t in pairs]
    if pairs:
        sc=[max(1,abs(b),max(map(abs,row))) for b,row in zip(rhs,rows)]
        mat=np.array([[v/s for v in row] for row,s in zip(rows,sc)])
        br=np.array([b/s for b,s in zip(rhs,sc)])
    else: mat=br=sc=None
    return pairs,rows,rhs,ub,mat,br,sc

def val(p,z):
    if z is None: return (-1)**(len(p)-1)*p[-1]
    a=-z.numerator; b=z.denominator; v=0
    for j,u in enumerate(reversed(p)): v=v*a+u*b**j
    return v

def check(models,G,D,z,sgn):
    g=sgn*val(G,z)
    if g<=0: return False,(0,"uniform")
    dv=[0]+[sgn*val(p,z) for p in D[1:]]
    for a,(pairs,rows,rhs,ub,mat,br,sc) in enumerate(models,1):
        base=g+dv[a]
        if base<=0: return False,(a,"one circuit")
        obj=[dv[d] for d,t in pairs]
        if base+sum(min(0,v)*u for v,u in zip(obj,ub))>0: continue
        sol=linprog(np.array(obj)/float(base),A_ub=mat,b_ub=br,
                    bounds=[(0,v) for v in ub],method="highs")
        assert sol.success,sol.message
        if sol.fun < -1-1e-7: return False,(a,round(1+sol.fun,6))
        # Verify a rational lower bound using ONLY integer arithmetic.
        # y>=0: min obj*x >= -y*rhs + sum min(0,obj_i+(y*A)_i)*ub_i.
        den=10**14
        yy=[max(0,round(float(-v)*den*base/s))
            for v,s in zip(sol.ineqlin.marginals,sc)]
        low=den*base-sum(v*b for v,b in zip(yy,rhs))
        red=[den*v for v in obj]
        for v,row in zip(yy,rows):
            if v:
                for i,u in enumerate(row): red[i]+=v*u
        low+=sum(min(0,v)*b for v,b in zip(red,ub))
        if low<=0: return False,(a,"uncertified",round(1+sol.fun,6))
    return True,None

def test(r,k):
    n=r+k; G=single(r,n,0)
    D=[None]+[tuple(x-y for x,y in zip(single(r,n,c),G)) for c in range(1,r+1)]
    models=[model(r,k,a,G,D) for a in range(1,r+1)]
    roots=sorted(-v.real for v in np.roots(np.array(G[::-1],dtype=float)))
    nodes=[]; failures=[]
    # Constant and leading coefficients need no LP: both dominate Boolean.
    for j,(lo,hi) in enumerate(zip(roots,roots[1:]),1):
        used=set()
        for w in [0.5,0.65,0.35,0.8,0.2,0.9,0.1,0.95,0.05]:
            target=lo**(1-w)*hi**w
            for den in [max(5,int(3/target)),max(100,int(50/target))]:
                z=Q(float(target)).limit_denominator(den)
                if z in used or not lo<float(z)<hi: continue
                used.add(z)
                ok,err=check(models,G,D,z,(-1)**j)
                if ok: break
            else: continue
            break
        else:
            failures.append((j,err));continue
        nodes.append(str(z))
    return nodes,failures

for c in [0,2,5]:
    print("r=5 n=8 actual single, c=",c,single(5,8,c))
g=single(5,8,0); g2=single(5,8,2); g5=single(5,8,5)
print("actual disjoint circuits {0,1}, {2,3,4,5,6}:",
      tuple(x+y-z for x,y,z in zip(g2,g5,g)))
print("unrealizable c=2 endpoint at (5,8):",
      [Q(x)+Q(C(8,2),C(6,2))*(y-x) for x,y in zip(g,g2)])
total=0
for r in range(5,21):
    failed=[]
    for k in range(2,9):
        nodes,errs=test(r,k)
        if errs: failed.append((k,errs))
        else: total+=1
        if k==8 and not errs: print("k=8 rank",r,"interior z:",nodes)
    print("rank",r,"unresolved:",failed,flush=True)
print("fully certified fixed (r,k) families:",total,"/112")
```
