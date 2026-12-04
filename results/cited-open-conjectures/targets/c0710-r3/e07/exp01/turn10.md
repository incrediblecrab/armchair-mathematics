```python
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod

# Resolve the only four-index overlap still ambiguous among the 60 sets.
# On E: y²=x(x+23²)(x+24²), compute the full 2-Selmer group, mod torsion.
R=(0,-529,-576)
S=(-1,2,3,23,47)
def sf(n):
    v=-1 if n<0 else 1
    n=abs(n)
    for p in S[1:]:
        while n%p==0:
            n//=p
            v=v//p if v%p==0 else v*p
    assert isqrt(n)**2==n
    return v
def lc(n,p):
    if p==0: return int(n<0)
    v=0
    while n%p==0: n//=p; v^=1
    if p==2: return v|{1:0,3:6,5:4,7:2}[n%8]
    return v|2*int(pow(n%p,(p-1)//2,p)!=1)
def delta(x):
    v=[x-r for r in R]
    if 0 in v: v[v.index(0)]=prod(t for t in v if t)
    return v
def code(D,p):
    k=1 if p==0 else 3 if p==2 else 2
    return lc(D[0],p)|(lc(D[1],p)<<k)
def span(B):
    A={0}
    for v in B: A|={w^v for w in A}
    return A
local={}
for p in (0,2,3,23,47):
    k=1 if p==0 else 3 if p==2 else 2
    B=span([code(delta(r),p) for r in R])
    m=1
    if p:
        for _ in range(20):
            for r in R:
                for u in (range(1,32,2) if p==2 else range(1,p)):
                    D=delta(r+m*u)
                    if lc(prod(D),p)==0: B=span((*B,code(D,p)))
                    if len(B)==2**k: break
                if len(B)==2**k: break
            if len(B)==2**k: break
            m*=p
    assert len(B)==2**k
    local[p]=B
ds=[prod(t for t,f in zip(S,v) if f) for v in product((0,1),repeat=len(S))]
Sel={(a,b,sf(a*b)) for a,b in product(ds,repeat=2) if all(code((a,b),p) in V for p,V in local.items())}
def times(A,B): return tuple(sf(a*b) for a,b in zip(A,B))
tor={(1,1,1)}
for x in (*R,552,-552):
    D=tuple(map(sf,delta(x)))
    tor|={times(v,D) for v in tor}
assert len(tor)==4 and tor<=Sel
print("Four-shape (0,23,24,47): Selmer size",len(Sel),"torsion image",sorted(tor))
cosets=[]
todo=Sel-tor
while todo:
    D=min(todo,key=lambda v:(max(map(abs,v)),sum(map(abs,v)),v))
    cosets.append(D)
    todo-={times(D,v) for v in tor}
print("Nontrivial coset representatives:",cosets,flush=True)

# Search the 2-coverings directly. Parametrize one of their three conics
# by lines through a small rational point, then test the remaining square.
def issq(n): return n>=0 and isqrt(n)**2==n
def conic_base(A,B,C):
    # A*x²+B*y²+C*z²=0.
    sols=[]
    for z in range(33):
        for x in range(65):
            n=-C*z*z-A*x*x
            if n%B or not issq(n//B): continue
            y=isqrt(n//B)
            if gcd(x,y,z)==1 and z: sols.append((x,y,z))
    return min(sols,key=lambda v:sum(v)) if sols else None
def searches(D):
    out=[]
    for V in {times(D,t) for t in tor}:
        for i,j in combinations(range(3),2):
            k=3-i-j
            A,B,C=V[i],-V[j],R[i]-R[j]
            g=gcd(A,B,C); A//=g; B//=g; C//=g
            P=conic_base(A,B,C)
            if P:
                x,y,z=P
                # Line direction (s,t,0); second conic point is
                # (A*s²+B*t²)*P - 2*(A*x*s+B*y*t)*(s,t,0).
                out.append((max(abs(A*x),abs(B*y),abs(A*z),abs(B*z)),
                            V,i,j,k,A,B,P))
    return sorted(out)
def seek(rec,bound):
    _,V,i,j,k,A,B,(x,y,z)=rec
    # Sieve the remaining homogeneous quartic modulo small primes, including
    # both finite slopes and the t=0 chart. All subsequent tests are integral.
    def forms(s,t):
        L=A*s*s+B*t*t
        M=2*(A*x*s+B*y*t)
        U=L*x-M*s
        W=L*z
        return U,W,V[k]*(V[i]*U*U+(R[i]-R[k])*W*W)
    mods=[]
    for p in (7,11,13,17,19,29,31,37,41):
        qr={x*x%p for x in range(p)}
        good={s for s in range(p) if forms(s,1)[2]%p in qr}
        inf=forms(1,0)[2]%p in qr
        if len(good)<p: mods.append((p,good,inf))
    for t in range(1,bound+1):
        poss=bytearray(b'\1')*(2*bound+1)
        for p,good,inf in mods:
            if t%p==0:
                if not inf: break
            else:
                bad=set(range(p))-{s*t%p for s in good}
                for d in bad:
                    start=(d+bound)%p
                    poss[start::p]=bytes(len(poss[start::p]))
        else:
            for a,on in enumerate(poss):
                if not on: continue
                s=a-bound
                if gcd(s,t)!=1: continue
                U,W,N=forms(s,t)
                if W and issq(N):
                    X=R[i]+F(V[i]*U*U,W*W)
                    YY=prod(X-r for r in R)
                    assert issq(YY.numerator) and issq(YY.denominator)
                    return X,F(isqrt(YY.numerator),isqrt(YY.denominator))
for D in cosets:
    recs=searches(D)
    print("Coset",D,"conic parametrizations",len(recs),flush=True)
    hit=None
    for B,n in [(100,20),(600,10),(2500,3)]:
        for rec in recs[:n]:
            hit=seek(rec,B)
            if hit: break
        if hit: break
    print("Rational nontorsion witness (None is not an exclusion):",hit,flush=True)
```
