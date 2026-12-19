```python
from fractions import Fraction as F
from collections import Counter
from math import gcd, prod

roots = [(-200,-75,-24), (196,441,900)]
branch = (-15,-10,-7,7,10,15)
seed = (0,1,2,11,17,35)
def v(z,p):
    if not z: return 10**6
    n=0
    while z%p==0:
        n+=1
        z//=p
    return n

# Each 1+i*lambda is the ratio of the indicated normalized branch
# factor to (s+7)/12. Verify as identities of linear polynomials.
for i,e in zip(seed,(-7,-10,-15,15,10,7)):
    assert (5-i)*(5-e)==60 and (35+5*i)*(5-e)==-60*e

def compatible(S,U,p,n):
    classes=set()
    for e in branch:
        a,b=S-e*U,5-e
        k,j=v(a,p),v(b,p)
        if k+(3 if p==2 else 1)>n: continue
        mod=8 if p==2 else p
        w=a//p**k*pow(b//p**j,-1,mod)%mod
        classes.add(((k-j)%2,w if p==2 else pow(w,(p-1)//2,p)))
    return len(classes)<=1

def primitive_disk_height(S,U,p,n):
    # Work on the ORIGINAL models. On the allowed dyadic disk,
    # Turn 5 verified (mu1,mu2)=(8/4,12/4) for all 2048 lifts.
    if p==2:
        assert U==1 and S%32==5
        return (0,F(2),F(3))
    b=v(210,p)
    assert n>b
    intercept=2*min(v(S,p),b)
    mus=[]
    for j,R in enumerate(roots):
        pair=[(e,v(e-f,p)) for i,e in enumerate(R) for f in R[i+1:] if (e-f)%p==0]
        if not pair:
            mus.append(F(0))
            continue
        (e,m),=pair
        if j==0:
            den=U
            num=(25-e)*U**2-S**2
            if U%p==0:  # then x1 has a pole throughout the disk
                mus.append(F(0))
                continue
        else:
            den=S
            num=44100*U**2-e*S**2
            if v(S,p)>b:
                mus.append(F(0))
                continue
        h=v(den,p)
        assert h<n
        # The numerator for x2 changes by a multiple of p^(n+h)
        # when S is lifted, and by p^n at least. Use the latter bound.
        assert n>=2*h+m,(S,U,p,n,j,m)
        r=max(0,min(m,v(num,p)-2*h))
        mus.append(F(r*(2*m-r),2*m))
    return (intercept,*mus)

for p,n in [(2,5),(3,5),(5,5),(7,4),(11,2),(17,2)]:
    M=p**n
    C=Counter()
    for S,U in [(i,1) for i in range(M)]+[(1,i) for i in range(0,M,p)]:
        if compatible(S,U,p,n):
            C[primitive_disk_height(S,U,p,n)]+=1
    print("p, depth, (intercept,mu1,mu2):multiplicity, absolute target:",
          p,n,{tuple(map(str,k)):z for k,z in C.items()},
          sorted({str(a-b+c) for a,b,c in C}))

# A minimal auxiliary certificate using only E1 and p=61.
# In particular this does not depend on the sign chosen for Y.
p=61
def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z and (y+w)%p==0:return None
    A=-sum(roots[0])
    B=sum(roots[0][i]*roots[0][j] for i in range(3) for j in range(i))
    m=((3*x*x+2*A*x+B)*pow(2*y,-1,p) if x==z else (w-y)*pow(z-x,-1,p))%p
    t=(m*m-A-x-z)%p
    return (t,(m*(x-t)-y)%p)
sq={i*i%p for i in range(p)}
N=1+sum(sum((y*y-prod(x-e for e in roots[0]))%p==0 for y in range(p)) for x in range(p))
rows=[]
for S,U in [(i,1) for i in range(p)]+[(1,0)]:
    ds=[(S-e*U)*pow(5-e,-1,p)%p for e in branch]
    if len({d in sq for d in ds if d})>1:continue
    for y in range(p):
        if (y*y-prod(e*e*U*U-S*S for e in (7,10,15)))%p:continue
        Q=((25-S*S)%p,y) if U else None
        D=add(Q,Q)
        rows.append((S,U,y,Q,add(D,D)))
print("#E1(F61), (S,U,Y,Q1,4Q1):",N,rows)
assert N==52 and rows and all(row[-1] is not None for row in rows)
```
