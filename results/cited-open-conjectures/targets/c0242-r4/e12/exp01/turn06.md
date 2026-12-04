```python
from math import comb, isqrt
from fractions import Fraction
from time import monotonic
from importlib.util import find_spec
from sympy import Matrix, primerange

# At n=8225 only the all-zero depth-79 prefix survived the conditional
# 4111 join. For this prefix the ADDITIVE reflected sector alone is useful:
# S_d=F(d)+F(n-d) in {0,1,2}. If S_d=0, both original bits are zero.
# Join several consecutive prime constraints into one exact interval lattice.
# Test the whole ternary box by lattice enumeration around its center, not
# just the shortest vector or a floating-point estimate.
def weights(n,d,p):
    r=n-p
    if d>r:
        return (0,0)
    x=(2*d-n)%p
    a=((-1)**d*comb(r,min(d,r-d)))%p
    if n%2:
        a=a*x%p
    return a,a*x*x%p

def basis(n,s,t,ps):
    D=t-s
    B=[[int(i==j) for j in range(D)] for i in range(D)]
    for p in ps:
        r=n-p
        a,b=r-s-1,r-s
        assert 0<=a<b<D and B[a][a]==B[b][b]==1
        assert sum(abs(x) for x in B[a])+sum(abs(x) for x in B[b])==2
        w=[weights(n,i,p) for i in range(s,t)]
        u,v=w[a]
        x,y=w[b]
        inv=pow((u*y-v*x)%p,-1,p)
        for i,row in enumerate(B):
            if i in (a,b):
                continue
            c=sum(z*h for z,(h,_) in zip(row,w))%p
            e=sum(z*h for z,(_,h) in zip(row,w))%p
            h=(inv*(x*e-y*c))%p
            k=(inv*(v*c-u*e))%p
            row[a]+=h if 2*h<=p else h-p
            row[b]+=k if 2*k<=p else k-p
        B[a][a]=B[b][b]=p
    assert all(B[i][j]==0 for i in range(D) for j in range(i))
    prod=1
    for p in ps:
        prod*=p*p
    from math import prod as product
    assert product(B[j][j] for j in range(D))==prod
    return B

def reduced(B):
    if find_spec("flint") is not None:
        from flint import fmpz_mat
        R=fmpz_mat(B).lll()
        return [[int(R[i,j]) for j in range(len(B))] for i in range(len(B))]
    return [list(map(int,row)) for row in Matrix(B).lll(delta=Fraction(3,4)).tolist()]

def exact_gs(B,center):
    # Fraction-free Gram elimination. Include the center as a final vector.
    A=B+[center]
    D=len(B)
    G=[[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
    mu=[[None]*D for _ in A]
    norms=[]
    prev=1
    for k in range(D):
        pivot=G[k][k]
        assert pivot>0
        norms.append(Fraction(pivot,prev))
        for i in range(k+1,D+1):
            mu[i][k]=Fraction(G[i][k],pivot)
        for i in range(k+1,D+1):
            for j in range(i,D+1):
                q,r=divmod(G[i][j]*pivot-G[i][k]*G[j][k],prev)
                assert not r
                G[i][j]=G[j][i]=q
        prev=pivot
    return norms,mu,prev

def cube(B,maxnodes=300000):
    D=len(B)
    norms,mu,det2=exact_gs(B,[1]*D)
    # Row denominator clearing permits integer-only recursion and pruning:
    # at level j, the offset is a rational with a fixed denominator L[j].
    from math import lcm
    L=[lcm(*(mu[i][j].denominator for i in range(j+1,D+1))) for j in range(D)]
    U=[[int(mu[i][j]*L[j]) if i>j else 0 for j in range(D)] for i in range(D+1)]
    den=lcm(*(q.denominator*h*h for q,h in zip(norms,L)))
    cost=[q.numerator*(den//(q.denominator*h*h)) for q,h in zip(norms,L)]
    rem=U[-1][:]
    z=[0]*D
    nodes=0
    count=0
    union=0
    first=[next(i for i,row in enumerate(B) if row[k]) for k in range(D)]
    closes=[[k for k in range(D) if first[k]==j] for j in range(D)]
    def walk(j,r):
        nonlocal nodes,count,union
        nodes+=1
        if nodes>maxnodes:
            raise TimeoutError
        if j<0:
            v=[sum(row[k]*a for a,row in zip(z,B) if a) for k in range(D)]
            assert all(0<=x<=2 for x in v)
            union |= sum(1<<k for k,x in enumerate(v) if x)
            count+=1
            return
        y=rem[j]
        b=isqrt(r//cost[j])
        lo=-((b-y)//L[j])
        hi=(b+y)//L[j]
        for a in range(lo,hi+1):
            z[j]=a
            if any(not 0<=sum(z[i]*B[i][k] for i in range(j,D))<=2 for k in closes[j]):
                continue
            if a:
                for k in range(j):
                    rem[k]-=a*U[j][k]
            walk(j-1,r-cost[j]*(a*L[j]-y)**2)
            if a:
                for k in range(j):
                    rem[k]+=a*U[j][k]
    try:
        walk(D-1,D*den)
    except TimeoutError:
        return None,nodes,None
    assert count>0  # the zero vector was feasible
    return count,nodes,union

def test(n,s,ps,maxnodes=300000):
    t=n-ps[-1]+1
    B=basis(n,s,t,ps)
    R=reduced(B)
    # Reduction is only a speed-up: certify that it preserved the entire lattice.
    # B is upper triangular. Solve R=T*B integrally, then verify det(T)=+-1
    # via the exact Gram determinant already available for R (square case).
    prod=1
    for p in ps:
        prod*=p*p
    for row in R:
        a=row[:]
        for i,br in enumerate(B):
            q,r=divmod(a[i],br[i])
            assert not r
            if q:
                for j in range(i,len(B)):
                    a[j]-=q*br[j]
    _,_,det2=exact_gs(R,[1]*len(B))
    assert det2==prod**2
    count,nodes,mask=cube(R,maxnodes)
    forced=(t-s if not mask else (mask&-mask).bit_length()-1) if mask is not None else None
    return t,count,nodes,forced

# Brute check the order, sign, CVP radius, and union-of-support certificate.
for n,s,p in ((39,4,29),(43,7,29),(47,9,31),(42,6,31)):
    from itertools import product
    t=n-p+1
    if t-s>9:
        continue
    us=0
    num=0
    for v in product(range(3),repeat=t-s):
        support=[(i,x) for i,x in zip(range(s,t),v) if x]
        moment=lambda j:sum(x*(-1)**i*comb(n,i)*(2*i-n)**j for i,x in support)
        if all(moment(j)%p==0 for j in (n%2,n%2+2)):
            num+=1
            us|=sum(1<<(i-s) for i,x in support)
    T,c,nodes,f=test(n,s,[p])
    assert c==num and f==(t-s if not us else (us&-us).bit_length()-1)
    print("ternary interval control",n,s,t,c,f,flush=True)

n=8225
s=79
primes=list(reversed(list(primerange(n//2+1,n+1))))
start=monotonic()
history=[]
while s<n//2 and monotonic()-start<225:
    ps=[p for p in primes if n-p>=s+1]
    if not ps:
        break
    choices=[]
    for j in range(1,min(11,len(ps))+1):
        D=n-ps[j-1]+1-s
        if D>69:
            break
        # Ranking only. No rejection follows from a density estimate.
        choices.append((D-1.6*sum(p.bit_length() for p in ps[:j]),j,D))
    if not choices:
        break
    # Prefer the smallest prospective block with ample modular information.
    trials=sorted(choices,key=lambda a:(a[0]>-a[2]*0.55,a[2] if a[0]<=-a[2]*0.55 else a[0]))
    progressed=False
    for _,j,D in trials[:5]:
        T,c,nodes,f=test(n,s,ps[:j],120000)
        if len(history)<8 or D>=40 or not f:
            print("joint interval",s,T,ps[:j],"box count",c,"nodes",nodes,
                  "leading shells forced zero",f,flush=True)
        if f:
            history.append((s,T,c,nodes,f))
            s+=f
            progressed=True
            break
        if monotonic()-start>225:
            break
    if not progressed:
        break
print("unrestricted zero-prefix certificate depth",s,"of",n//2+1,
      "complete lattice joins",len(history),"largest certified block",
      max((b-a for a,b,*_ in history),default=0),
      "last joins",history[-6:],"seconds",round(monotonic()-start,2),flush=True)
if s>=n//2:
    assert s<=n//2+1
    if s==n//2:
        # The last reflected pair is all that remains; its additive moment
        # coefficient is nonzero.
        assert comb(n,s)*(2*s-n)!=0
    print("EXCLUDED",n,"only normalized profile: empty; full integer moments",(0,0,0,0))
```
