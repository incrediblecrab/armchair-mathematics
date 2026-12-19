```python
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod

# Only this symmetric-six quotient still affects the marginal coverage.
# Translate the smaller root to zero: (4^2,15^2,26^2) -> (0,209,660).
R=(0,209,660)
S=(-1,2,3,5,11,19,41)
def sq(n): return n>=0 and isqrt(n)**2==n
def sf(n):
    assert n
    v=-1 if n<0 else 1
    n=abs(n)
    for p in S[1:]:
        while n%p==0:
            n//=p
            v=v//p if v%p==0 else v*p
    assert sq(n)
    return v
def lc(n,p):
    assert n
    if not p: return int(n<0)
    v=0
    while n%p==0: n//=p; v^=1
    if p==2: return v|{1:0,3:6,5:4,7:2}[n%8]
    return v|2*int(pow(n%p,(p-1)//2,p)!=1)
def delta(x):
    d=[x-r for r in R]
    if 0 in d: d[d.index(0)]=prod(t for t in d if t)
    return d
def span(B):
    V={0}
    for b in B: V|={v^b for v in V}
    return V
def code(D,p):
    k=1 if not p else 3 if p==2 else 2
    return lc(D[0],p)|(lc(D[1],p)<<k)
local={}
for p in (0,*S[1:]):
    k=1 if not p else 3 if p==2 else 2
    V=span(code(delta(r),p) for r in R)
    if p:
        m=1
        for _ in range(24):
            for r in R:
                for u in (range(1,32,2) if p==2 else range(1,p)):
                    d=delta(r+m*u)
                    if not lc(prod(d),p): V=span((*V,code(d,p)))
                    if len(V)==2**k: break
                if len(V)==2**k: break
            if len(V)==2**k: break
            m*=p
    assert len(V)==2**k
    local[p]=V
ds=[prod(t for t,f in zip(S,v) if f) for v in product((0,1),repeat=len(S))]
Sel={(a,b,sf(a*b)) for a,b in product(ds,repeat=2)
     if all(code((a,b),p) in V for p,V in local.items())}
def times(A,B): return tuple(sf(a*b) for a,b in zip(A,B))
tor={(1,1,1)}
for r in R:
    D=tuple(map(sf,delta(r)))
    tor|={times(v,D) for v in tor}
assert len(tor)==4 and tor<=Sel
ordering=lambda v:(max(map(abs,v)),sum(map(abs,v)),v)
reps=[]
todo=Sel-tor
while todo:
    D=min(todo,key=ordering)
    reps.append(D); todo-={times(D,t) for t in tor}
print("Symmetric shape (0,11,22,30,41,52), first quotient roots",R,
      "full 2-Selmer size",len(Sel),"2-torsion image",sorted(tor),
      "other coset representatives",reps,flush=True)

# Search the locally soluble 2-coverings, not the original cubic point height.
# Retain a primitive point on each of the three conics for a possible pairing.
def base(A,B,C):
    if sq(-A*B):
        x,y=abs(B),isqrt(-A*B)
        g=gcd(x,y)
        return x//g,y//g,0
    best=None
    for z in range(1,101):
        for x in range(151):
            n=-C*z*z-A*x*x
            if n%B or not sq(n//B): continue
            y=isqrt(n//B)
            if gcd(x,y,z)==1 and (best is None or sum(best)>x+y+z): best=x,y,z
    return best
def conics(D):
    out=[]
    for i,j in combinations(range(3),2):
        k=3-i-j
        A,B,C=D[i],-D[j],R[i]-R[j]
        g=gcd(A,B,C); A//=g; B//=g; C//=g
        P=base(A,B,C)
        if P is not None: out.append((i,j,k,A,B,C,P))
    return out
def parametrizations(D):
    charts=[]
    for V in sorted({times(D,t) for t in tor},key=ordering):
        for i,j,k,A,B,C,P in conics(V):
            # For P_z=0, take directions in x,z instead of x,y.
            b=P.index(next(a for a in P if a)) if not P[2] else 2
            h,l=[i for i in range(3) if i!=b]
            coeff=(A,B,C)
            def forms(s,t,h=h,l=l,P=P,i=i,k=k,V=V,coeff=coeff):
                L=coeff[h]*s*s+coeff[l]*t*t
                M=2*(coeff[h]*P[h]*s+coeff[l]*P[l]*t)
                Z=[e*L for e in P]; Z[h]-=M*s; Z[l]-=M*t
                U,W=Z[0],Z[2]
                return U,W,V[k]*(V[i]*U*U+(R[i]-R[k])*W*W)
            charts.append((max(abs(coeff[a]*P[b]) for a in range(3) for b in range(3)),
                           V,i,k,forms))
    return sorted(charts,key=lambda r:r[0])
def seek(rec,B):
    _,V,i,k,forms=rec
    sieves=[]
    for p in (7,13,17,23,29,31,37,43,47,53):
        qr={x*x%p for x in range(p)}
        good={s for s in range(p) if forms(s,1)[2]%p in qr}
        if len(good)<p:
            sieves.append((p,[{(s*t+B)%p for s in range(p) if s not in good}
                              for t in range(p)],forms(1,0)[2]%p in qr))
    for t in range(1,B+1):
        flags=bytearray(b'\1')*(2*B+1)
        for p,bad,inf in sieves:
            if not t%p:
                if not inf: break
            else:
                for a in bad[t%p]:
                    flags[a::p]=bytes(len(flags[a::p]))
        else:
            for a,on in enumerate(flags):
                if not on: continue
                s=a-B
                if gcd(s,t)!=1: continue
                U,W,N=forms(s,t)
                if not W or not sq(N): continue
                X=R[i]+F(V[i]*U*U,W*W)
                Y2=prod(X-r for r in R)
                assert sq(Y2.numerator) and sq(Y2.denominator)
                return X,F(isqrt(Y2.numerator),isqrt(Y2.denominator))
for D in reps:
    print("Coset",D,"tangent bases (i,j,k,A,B,C,P):",conics(D),flush=True)
for D in reps:
    charts=parametrizations(D); hit=None
    for B,n in ((100,12),(500,8),(1800,3)):
        for chart in charts[:n]:
            hit=seek(chart,B)
            if hit: break
        if hit: break
    if hit:
        print("Point on y²=prod(x-r), r in",R,":",tuple(map(str,hit)),
              "nontrivial Kummer coset:",D,
              "untranslated x:",hit[0]+16,flush=True)
        break
else:
    print("No rational witness in these charts; a search miss does not decide the rank.")
```
