```python
from ctypes.util import find_library
from shutil import which
from math import comb,isqrt
from time import monotonic
from fractions import Fraction
import sympy as sp

print("native", {s:find_library(s) for s in
      ("z3","gmp","gmpxx","mpfr","glpk","cbc","Cbc","scip","highs","lapack","cddgmp")},
      {s:which(s) for s in ("g++","clang++","gcc","z3","scip","cbc","glpsol")},
      flush=True)

# Separate the necessary equations on the folded difference word D(k)=F(k)-F(n-k).
# Its alphabet is {-1,0,1}; once D is proved identically zero the remaining two
# equations have a binary unknown. No symmetry assumption in the first search.
def primes(n):
    return [p for p in range(n//2+1,n+1) if sp.isprime(p)][::-1]

def lattice(n,a,ps,diff=True):
    end=n-min(ps)
    keys=list(range(a,end+1))
    m=len(keys)
    B=[[int(i==j) for j in range(m)] for i in range(m)]
    js=[j for j in range(4) if (n+j)%2==int(diff)]
    for p in ps:
        h=n-p
        C0=[]
        for k in keys:
            w=(-1)**k*comb(h,k)%p if k<=h else 0
            C0.append([w*pow(2*k-n,j,p)%p for j in js])
        C=[[sum(x*v[j] for x,v in zip(b,C0))%p for j in range(2)] for b in B]
        for j in range(2):
            t=next((i for i in range(m) if C[i][j]),None)
            if t is None: continue
            inv=pow(C[t][j],-1,p)
            for i in range(m):
                if i==t or C[i][j]==0: continue
                v=(C[i][j]*inv+p//2)%p-p//2
                B[i]=[x-v*y for x,y in zip(B[i],B[t])]
                C[i]=[(x-v*y)%p for x,y in zip(C[i],C[t])]
            B[t]=[p*x for x in B[t]]
            C[t]=[0]*2
    return B

# Fix the first coordinate at 1 (sign reversal for differences).
# A short dual relation is exact over the box if its allowed integer
# multiples contain just one value. Reduce the affine lattice dimension
# immediately; iterate in the lower-dimensional lattice.
def pin(B,off,i,t):
    from math import gcd
    rows=[list(b) for b in B]
    j=next((j for j,b in enumerate(rows) if b[i]),None)
    if j is None: return (rows,off) if off[i]==t else (None,None)
    a=rows.pop(j)
    for j,b in enumerate(rows):
        if not b[i]: continue
        d,s,u=int(a[i]),1,0
        e,v,w=int(b[i]),0,1
        while e:
            q=d//e
            d,e=e,d-q*e
            s,v=v,s-q*v
            u,w=w,u-q*w
        ai,bi=a[i]//d,b[i]//d
        a,rows[j]=[s*x+u*y for x,y in zip(a,b)],[-bi*x+ai*y for x,y in zip(a,b)]
    if (t-off[i])%a[i]: return None,None
    k=(t-off[i])//a[i]
    return rows,[x+k*y for x,y in zip(off,a)]

def gram(B,c):
    m=len(B)
    A=[[sum(x*y for x,y in zip(b,d)) for d in B]+[sum(x*y for x,y in zip(b,c))]
       for b in B]
    ds=[1]
    for j in range(m):
        pivot=A[j][j]
        assert pivot>0
        for i in range(j+1,m):
            t=A[i][j]
            for k in range(j+1,m+1):
                A[i][k]=(pivot*A[i][k]-t*A[j][k])//ds[-1]
        ds.append(pivot)
    return A,ds

def enumerate_box(n,a,ps,diff,limit=250000):
    tick=monotonic()
    B=lattice(n,a,ps,diff)
    m=len(B)
    B,off=pin(B,[0]*m,0,1)
    if B is None: return "excluded by gcd",0
    if not B: return "one tested", off
    B=[list(map(int,b)) for b in sp.Matrix(B).lll(delta=Fraction(4,5)).tolist()]
    # Fixed coordinate contributes zero radius, other coordinates are
    # +/-1 (center 0) or 0/1 (center 1/2).
    scale=1 if diff else 2
    c=[-scale*x+(0 if diff else 1) for x in off]
    c[0]=0
    r=m-1
    A,ds=gram(B,c)
    z=[0]*len(B)
    # After pinning x0, B spans that coordinate hyperplane, c is in it.
    nodes=0
    def rec(j,budget):
        nonlocal nodes
        nodes+=1
        if nodes>limit: raise TimeoutError
        if j<0:
            x=[u+sum(v*b[i] for v,b in zip(z,B)) for i,u in enumerate(off)]
            if all((-1 if diff else 0)<=v<=1 for v in x): return x
            return
        den=ds[j+1]
        num=A[j][len(B)]-scale*sum(z[k]*A[j][k] for k in range(j+1,len(B)))
        s=isqrt(budget.numerator*den*ds[j]//budget.denominator)
        l=-((s-num)//(scale*den))
        h=(num+s)//(scale*den)
        for t in range(l,h+1):
            z[j]=t
            res=rec(j-1,budget-Fraction((scale*t*den-num)**2,den*ds[j]))
            if res is not None: return res
    try:
        witness=rec(len(B)-1,Fraction(r))
        status="excluded" if witness is None else "modular survivor"
        if witness is not None:
            assert witness[0]==1
            for p in ps:
                h=n-p
                for j in range(4):
                    if (n+j)%2==int(diff):
                        assert not sum(v*(-1)**k*comb(h,k)*(2*k-n)**j
                                       for k,v in enumerate(witness,a) if k<=h)%p
    except TimeoutError:
        status="node limit"
    return status,nodes,round(monotonic()-tick,3)

n=8205
pr=primes(n)
i=next(i for i in range(1,len(pr)-3) if 120<n-pr[i-1]<1000
       and pr[i-1]-pr[i]>=18 and pr[i]-pr[i+1]<=8)
a=n-pr[i-1]+1
for d in (False,True):
    for cnt in (1,2,3,4):
        ps=pr[i:i+cnt]
        print("folded",n,a,ps,"dim",n-ps[-1]-a+1,"D" if d else "binary",
              enumerate_box(n,a,ps,d),flush=True)
```
