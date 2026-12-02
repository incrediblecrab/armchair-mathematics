```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from sympy import Poly, symbols

# Remove the valency cutoff for a separate, explicitly bounded family
# sweep. Test even folds: their new eigenvalue block is independent of r.
qs = (2,3,4,5,7,8,9,11,13,16)
cat = {}
def add(family, pars, b, c):
    b,c = tuple(b),tuple(c)
    assert c[0]==1 and all(v>0 for v in b+c)
    assert all(b[i]+c[i-1]<=b[0] for i in range(1,len(b)))
    if b[0]>256:
        cat.setdefault((b,c),(family,pars))

for m in range(6,15):
    I,J = range(m),range(1,m+1)
    for q in qs:
        g=lambda i:(q**i-1)//(q-1)
        for h in (0,1,2):
            n=m+h
            add("bilinear",(m,n,q),
                [(q**m-q**i)*(q**n-q**i)//(q-1) for i in I],
                [q**(i-1)*g(i) for i in J])
            n=2*m+h
            add("Grassmann",(m,n,q),
                [q**(2*i+1)*g(m-i)*g(n-m-i) for i in I],
                [g(i)**2 for i in J])
        for n in (2*m,2*m+1):
            add("alternating",(m,n,q),
                [q**(4*i)*(q**(n-2*i)-1)*(q**(n-2*i-1)-1)//(q*q-1) for i in I],
                [q**(2*i-2)*(q**(2*i)-1)//(q*q-1) for i in J])
            bb=[q**i*g(n-i) for i in range(n)]
            add("halved D polar",(m,n,q),
                [bb[2*i]*bb[2*i+1]//(q+1) for i in I],
                [g(2*i)*g(2*i-1)//(q+1) for i in J])
        add("Hermitian",(m,q),
            [(q**(2*m)-q**(2*i))//(q+1) for i in I],
            [q**(i-1)*(q**i-(-1)**i)//(q+1) for i in J])
        pe={1,q,q*q}
        if q in (4,9,16):
            s={4:2,9:3,16:4}[q]
            pe.update([s,s*q])
        for v in pe:
            add("dual polar",(m,q,v),[v*q**i*g(m-i) for i in I],[g(i) for i in J])
        if m%2:
            k=g((m+1)//2)
            add("doubled Grassmann",(m,q),[k-g((i+1)//2) for i in I],
                [g((i+1)//2) for i in J])

def layers(b,c):
    out=[1]
    for v,w in zip(b,c):
        z,rem=divmod(out[-1]*v,w)
        if rem: return None
        out.append(z)
    return out

def signs(b,c,pairs):
    k,m=b[0],len(b)
    d=2*m
    a=[k-b[i]-(c[i-1] if i else 0) for i in range(m)]
    bc=[b[i]*c[i] for i in range(m-1)]
    prod=[1]
    for v in b: prod.append(prod[-1]*v)
    def minors(z):
        n,s=z.numerator,z.denominator
        p=[1,n-a[0]*s]
        for i in range(1,m):
            p.append((n-a[i]*s)*p[-1]-s*s*bc[i-1]*p[-2])
        return p
    lo,hi=F(0),F(k)
    for it in range(256):
        mid=(lo+hi)/2
        p=minors(mid)
        if min(p[1:])>0: hi=mid
        elif p[-1]==0 and min(p[:-1])>0: lo=hi=mid
        else: lo=mid
        if it%8!=7 and lo!=hi: continue
        pl,ph=minors(lo),minors(hi)
        def box(j):
            low=F(pl[j],lo.denominator**j*prod[j]) if min(pl[:j+1])>0 else F(0)
            return low,F(ph[j],hi.denominator**j*prod[j])
        x,X=box(1)
        out={}
        for r,j in pairs:
            y,Y=box(j); z=(d-j)**2
            bounds=((z*r-d*d*(r-1+Y),z*r-d*d*(r-1+y)),
                    (z*(r-1+x)-(d-1)**2*(r-1+Y),
                     z*(r-1+X)-(d-1)**2*(r-1+y)))
            out[r,j]=tuple(1 if l>0 else 0 if h<=0 else None for l,h in bounds)
        if all(None not in v for v in out.values()): return out,(lo,hi)
    return out,(lo,hi)

X=symbols("X")
def modular_obstruction(b,c,W):
    # For the leading m-layer block L, P=det(XI-L) and T is its
    # (0,0)-cofactor. A new root lambda has multiplicity W*T(lambda)/P'(lambda)
    # by the (0,0)-resolvent and the reflected cosine norm. For squarefree
    # P mod ell, integer multiplicities force H^ell=H mod P, H=W*T/P'.
    m=len(b); k=b[0]
    a=[k-b[i]-(c[i-1] if i else 0) for i in range(m)]
    for ell in (101,103,107,109,113,127,131,137,139,149,151,157):
        if W%ell==0: continue
        one=Poly(1,X,modulus=ell)
        def continuant(start):
            u,v=one,Poly(X-a[start]%ell,X,modulus=ell)
            for i in range(start+1,m):
                u,v=v,Poly(X-a[i]%ell,X,modulus=ell)*v-(b[i-1]*c[i-1]%ell)*u
            return v
        P=continuant(0)
        if P.gcd(P.diff()).degree(): continue
        H=((W%ell)*continuant(1)*P.diff().invert(P)).rem(P)
        e,u,v=ell,one,H
        while e:
            if e&1: u=(u*v).rem(P)
            v=(v*v).rem(P)
            e//=2
        rem=u-H
        if rem:
            return ell,tuple(int(z)%ell for z in rem.all_coeffs())
    return None

cnt=defaultdict(Counter)
examples={}
left=[]
uncertain=[]
cache={}
for (b,c),(fam,pars) in cat.items():
    N=cnt[fam]; N["quotients"]+=1
    m=len(b); d=2*m; base=layers(b,c)
    assert base is not None
    n=sum(base)
    rs=[]
    for r in range(3,(d*d-1)//(4*(d-1))+1):
        if c[-1]%r: continue
        N["folds"]+=1
        t=c[-1]//r
        B=b+((r-1)*t,)+c[-2::-1]
        C=c[:-1]+(t,)+b[::-1]
        if any(v<w for v,w in zip(B,B[1:])) or any(v>w for v,w in zip(C,C[1:])):
            continue
        s=layers(B,C)
        if s is None: continue
        assert sum(s)==r*n and s[-1]==r-1
        rs.append(r); N["integral monotone"]+=1
    if not rs: continue
    pairs=[(r,j) for r in rs for j in range(2,m) if r*j*(2*d-j)<d*d]
    out,bracket=signs(b,c,pairs)
    N["comparisons"]+=len(out)
    for r in rs:
        js=[j for rr,j in pairs if rr==r]
        if any(None in out[r,j] for j in js):
            uncertain.append((fam,pars,r,[(j,out[r,j]) for j in js],bracket))
        if any(out[r,j][0]==1 for j in js): N["beat d"]+=1
        wins=[j for j in js if out[r,j]==(1,1)]
        if not wins: continue
        N["beat both"]+=1
        # The modular obstruction is homogeneous in W when W is a unit.
        key=(b,c)
        if key in cache and (r-1)*n%cache[key]:
            obs=(cache[key],"unit rescaling of previous obstruction")
        else:
            obs=modular_obstruction(b,c,(r-1)*n)
        if obs:
            cache[key]=obs[0]
            N["bad multiplicity"]+=1
            examples.setdefault(fam,(pars,r,wins,bracket,obs))
        else:
            left.append((fam,pars,b,c,r,wins,bracket))
keys=("quotients","folds","integral monotone","comparisons","beat d","beat both","bad multiplicity")
print("High-valency even folds only. Columns:",keys)
for fam,N in sorted(cnt.items()): print(fam,*(N[k] for k in keys))
print("Total:",*(sum(N[k] for N in cnt.values()) for k in keys))
print("Unresolved score signs:",len(uncertain),uncertain[:3])
print("Modularly excluded examples (parameters,r,winning offsets,theta bracket,modular witness):")
for row in examples.items(): print(row)
print("Winners needing additional feasibility work:",len(left))
for fam,pars,b,c,r,wins,bracket in left[:30]: print(fam,pars,r,wins)
```
