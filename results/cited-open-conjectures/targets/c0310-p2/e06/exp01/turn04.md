```python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

# A[L,h] omits the common (1-t)^S prefactor and is divided by F(0).
# Test a uniform bound using extensions of the highest nonintersecting path.
H = [Q(0)]
for k in range(1, 260):
    H.append(H[-1] + Q(1,k))

@cache
def T(n,d):
    if n == 1:
        return (1,0,0)
    x = T(n,d-1) if d else (0,0,0)
    y = T(n-1,d)
    return tuple(x[h]+(n-1+d)*y[h]-(d*y[h-1] if h else 0)
                 for h in range(3))

@cache
def alloc(r,L):
    return tuple(tuple(u.count(i) for i in range(r))
                 for u in combinations_with_replacement(range(r),L))

def mul(x,y):
    a,b,c=x
    d,e,f=y
    return (a*d,a*e+b*d,a*f+b*e+c*d)

@cache
def entry(n):
    v=[1,0,0,0]
    for h in range(1,n+1):
        v=[(n+1-h)*x+(h*v[k-1] if k else 0) for k,x in enumerate(v)]
    return v

def original(J):
    @cache
    def det(mask):
        if not mask: return (1,0,0,0)
        i=mask.bit_count()-1
        v=[0]*4
        for j,x in enumerate(J):
            if (mask>>j)&1:
                a,b=entry(i+x),det(mask^(1<<j))
                sg=(-1)**((mask>>(j+1)).bit_count())
                for k in range(4):
                    v[k]+=sg*sum(a[h]*b[k-h] for h in range(k+1))
        return v
    return det((1<<len(J))-1)

def compute(J):
    N=tuple(j+1 for j in J)
    r,M,S=len(N),N[-1],sum(N)
    pairs=list(combinations(range(r),2))
    c0=prod(factorial(n-1) for n in N)*prod(N[j]-N[i] for i,j in pairs)
    A=[]
    E={}
    for L in range(4):
        z=[0,0,0]
        if L in (1,2):
            E[L,1]=E[L,2]=Q(0)
        for d in alloc(r,L):
            # For L=3 keep the signed assignments until grouped by endpoint.
            v=(1,0,0)
            for n,s in zip(N,d):
                v=mul(v,T(n,s))
            for i,j in pairs:
                a=N[j]-N[i]
                b=d[j]-d[i]
                v=mul(v,(a+b,-b,0))
            if L==3:
                K=tuple(sorted(n+s for n,s in zip(N,d)))
                groups[K]=groups.get(K,0)+v[0]
            else:
                z=[a+b for a,b in zip(z,v)]
            if L in (1,2):
                U=prod(Q(T(n,s)[0],factorial(n-1)) for n,s in zip(N,d))
                Z=sum(s*H[n-1] for n,s in zip(N,d))
                for i,j in pairs:
                    gap=N[j]-N[i]
                    b=d[j]-d[i]
                    U*=1+Q(max(0,b),gap)
                    Z+=Q(abs(b),gap)
                E[L,1]+=U*Z
                E[L,2]+=U*Z**2/2
        if L==3:
            assert all(x>=0 for x in groups.values())
            z[0]=sum(groups.values())
        A.append(tuple(Q(x,c0) for x in z))
    for L in (1,2):
        for h in range(1,4-L):
            assert abs(A[L][h])<=E[L,h]
    for L in range(3):
        assert (L+1)*A[L+1][0]>=M*(H[M]-H[L])*A[L][0], (J,L)
    c=(A[3][0]-S*A[2][0]+A[2][1]+comb(S,2)*A[1][0]
       -S*A[1][1]+A[1][2]-comb(S,3))
    exact3=A[3][0]
    # Replace even the computed size-three contribution by its insertion bound.
    insert3=M*(H[M]-H[2])*A[2][0]/3
    lower=(-S*A[2][0]+comb(S,2)*A[1][0]-comb(S,3)
           -E[2,1]-S*E[1,1]-E[1,2])
    return c0,c,exact3+lower,insert3+lower,A

cases={J for r in range(2,5) for J in combinations(range(10),r)
       if sum(J)+comb(r,2)>=6}
for r in (2,3,4,6,8):
    for j in (0,12,48,128):
        for gap in (1,3,11):
            J=tuple(j+gap*k for k in range(r))
            if sum(J)+comb(r,2)>=6:
                cases.add(J)
    for m in (32,96,250):
        cases.add(tuple(range(r-1))+(m,))
count=[0,0,0]
checked=0
for ix,J in enumerate(sorted(cases)):
    groups={}
    c0,c,bound,insert,A=compute(J)
    assert c>=bound>=insert
    if ix%19==0 or c<0:
        v=original(J)
        assert v[0]==c0 and v[3]==c*c0
        checked+=1
    count[0]+=c>0
    count[1]+=bound>=0
    count[2]+=insert>=0
    if J in ((2,3),(0,1,2),(0,1,2,250),(128,139)):
        print("J, floor(1000 * certified lower bound / true cubic), "
              "using exact size-three mass then insertion only:",
              J,(1000*bound)//c,(1000*insert)//c)
print("cases / independent determinant checks / positive true cubic / "
      "certified via derivative bounds / certified via insertion alone:",
      len(cases),checked,*count)

# Algebraic cutoff needs no factorials at huge M. H_M >= 1+p/2 for M >= 2^p.
# The displayed lost fraction bounds the S*A2, binom(S,3), and derivative
# losses relative to A3, dropping the nonnegative binom(S,2)*A1.
for r in (1,2,3,4,8,16,64):
    p=12*r+2
    M=2**p
    h=1+Q(p,2)
    beta=h-Q(3,2)
    lost=(3*r/beta+(r/beta)**3+
          6*(h/beta)**3*(Q(12*r**4,M)+Q(3*r**3,M)/h+Q(9*r*r,2*M*M)))
    assert lost<1 and M>=1000*r**4
    print("r, log2(sufficient max N), guaranteed retained parts per 1000 of A3:",
          r,p,(1000*(1-lost))//1)
```
