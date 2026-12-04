```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import gcd, prod, isqrt
import numpy as np
from sympy import factorint, primerange

# The twenty rank-at-most-one curves with an unresolved covering class in turn 4.
targets = """012346 012357 012467 013457 012468 012469 012568 013589
014568 012359 012579 012489 012368 012458 015679 023458 024569 013569
012379 023469""".split()
assert len(set(targets)) == 20

@lru_cache(None)
def sfint(a):
    assert a
    return (-1 if a < 0 else 1)*prod(int(p) for p,k in factorint(abs(a)).items() if k%2)

def sf(a):
    a=F(a)
    return sfint(a.numerator*a.denominator)

def twist(H):
    fs=[factorint(h) for h in H[1:]]
    c=1
    for p in set().union(*fs):
        vs=[int(f.get(p,0)) for f in fs]
        c*=int(p)**(max(vs)+(sum(vs)-max(vs))%2)
    assert c**5%prod(H[1:])==0 and isqrt(c**5//prod(H[1:]))**2==c**5//prod(H[1:])
    return c

def global_class(x,c,H):
    if x is None: return (1,)*5  # O, over T=0 on the sextic
    v=[c*(x+F(1,h)) for h in H[1:]]
    if 0 in v: v[v.index(0)]=prod(t for t in v if t)
    return tuple(map(sf,v))

def known(H,c,B=128):
    # Coordinate x=1/T. x=0 represents both sextic infinities.
    pts={None,F(0)}|{-F(1,h) for h in H[1:]}
    for b in range(1,B+1):
        for a in range(-B,B+1):
            if gcd(a,b)!=1: continue
            z=b*prod(b+a*h for h in H[1:])
            if z>=0 and isqrt(z)**2==z: pts.add(F(a,b))
    by={}
    for x in pts: by.setdefault(global_class(x,c,H),set()).add(x)
    D={(1,)*5}
    for d in by:
        if d not in D: D.update([tuple(sfint(a*b) for a,b in zip(e,d)) for e in D])
    return pts,by,D

def reduction(x,p):
    if x is None or x.denominator%p==0: return None
    return x.numerator*pow(x.denominator,-1,p)%p

def residue_data(H,c,p):
    chi=[0]+[1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(1,p)]
    roots=[-pow(h,-1,p)%p for h in H[1:]]
    assert len(set(roots))==5 and c%p
    disks={0:{None}}
    for x in range(p):
        v=[c*(x-e)%p for e in roots]
        if 0 in v: v[v.index(0)]=prod(z for z in v if z)%p
        if prod(chi[z] for z in v)==1:
            mask=sum((chi[z]<0)<<i for i,z in enumerate(v))
            disks.setdefault(mask,set()).add(x)
    return disks,chi

def annihilator(H,p,chi):
    # C: y^2=f(x)=prod(1+h*x), P=(0,1), O at infinity.
    # Since all 16 points of J[2] are rational, n=#J(F_p)/8 kills J(F_p).
    # In F_{p^2}, chi_2(z)=chi(Norm(z)), with u^2=nu nonsquare.
    nu=chi.index(-1)
    n1=p+1+sum(chi[prod(1+h*a for h in H[1:])%p] for a in range(p))
    n2=p*p+1+sum(chi[prod((1+h*a)**2-nu*(h*b)**2 for h in H[1:])%p]
                   for a in range(p) for b in range(p))
    order=(n1*n1+n2)//2-p
    assert (n1*n1+n2)%2==0 and order%16==0
    n=order//8
    M=p*p
    e1,e2=[-pow(h,-1,M)%M for h in H[1:3]]
    f=[1]
    for h in H[1:]:
        f=[(a+h*b)%M for a,b in zip(f+[0],[0]+f)]
    y=[1]
    inv2=pow(2,-1,M)
    for i in range(1,n):
        y.append(((f[i] if i<len(f) else 0)-sum(y[j]*y[i-j] for j in range(1,i)))*inv2%M)
    # Find (x-e1)(x-e2)U + yV in L((n+4)O), with a zero >=n at P.
    nu=(n+4)//2-1
    nv=(n-1)//2+1
    assert nu+nv==n+1
    A=np.zeros((n,n+1),dtype=np.int64)
    for j in range(nu):
        for k,z in enumerate((e1*e2,-e1-e2,1)):
            if j+k<n: A[j+k,j]=z%M
    for j in range(nv):
        if j<n: A[j:,nu+j]=y[:n-j]
    piv=[]; row=0
    for j in range(n+1):
        if row==n: break
        ids=np.flatnonzero(A[row:,j]%p)
        if not len(ids): continue
        i=row+int(ids[0])
        if i!=row: A[[i,row]]=A[[row,i]]
        A[row,j:]=A[row,j:]*pow(int(A[row,j]),-1,M)%M
        A[row+1:,j:]=(A[row+1:,j:]-A[row+1:,j,None]*A[row,j:])%M
        piv.append(j); row+=1
    assert row==n
    free,=set(range(n+1))-set(piv)
    v=np.zeros(n+1,dtype=np.int64); v[free]=1
    for i in range(n-1,-1,-1):
        j=piv[i]
        v[j]=-int(A[i]@v)%M
    assert np.all(A@v%M==0)
    def ev(coeff,z): return sum(int(a)*pow(z,i,M) for i,a in enumerate(coeff))%M
    # Residual zeros S_i reduce to the distinct branch points R_i at e_i.
    # Writing the function as A0+yV, their local y-coordinates are
    # -V(e_i)*f'(e_i)/A0'(e_i) mod p^2. Thus log(n[P-O])/p on
    # (dx/(2y), x dx/(2y)) is the sum of V(e_i)/(p*A0'(e_i))*(1,e_i).
    u=w=0
    for e,other in ((e1,e2),(e2,e1)):
        z=ev(v[nu:],e); der=(e-other)*ev(v[:nu],e)%p
        assert z%p==0 and der
        t=z//p*pow(der,-1,p)%p
        u+=t; w+=e*t
    return u%p,w%p,n

complete={}; partial={}
for tag in targets:
    H=tuple(map(int,tag)); c=twist(H)
    pts,by,D=known(H,c)
    # At most 2^(4+1) global J(Q)/2 classes by the previous rank bound.
    # If our explicit points don't span this many, don't assume they do.
    if len(D)!=32:
        partial[tag]=("global image not spanned",len(D))
        print(tag,partial[tag],flush=True)
        continue
    remain=set(D); cert=Counter(); ann=[]
    for p in primerange(5,44):
        if any((a-b)%p==0 for a,b in combinations(H,2)): continue
        disks,chi=residue_data(H,c,p)
        def mask(d):
            assert all(a%p for a in d)
            return sum((chi[a%p]<0)<<i for i,a in enumerate(d))
        killed={d for d in remain if mask(d) not in disks}
        cert["local sieve"]+=len(killed); remain-=killed
        if not remain: break
        matching={}
        for d in remain:
            allowed=disks[mask(d)]
            red={reduction(x,p) for x in by.get(d,())}
            if allowed<=red: matching[d]=allowed
        if not matching: continue
        u,w,n=annihilator(H,p,chi)
        ann.append((p,n,u,w))
        if not (u or w): continue
        # The annihilating differential is (w-u*x)dx/(2y) mod p.
        # A nonzero value gives at most one rational point per residue disk.
        # Both signs above a nonbranch x are included among the known points.
        for d,allowed in matching.items():
            if all((u if x is None else w-u*x)%p for x in allowed):
                remain.remove(d); cert["Chabauty"]+=1
        if not remain: break
    extra=sorted(1/x for x in pts if x is not None and x and all(x!=-F(1,h) for h in H[1:]))
    if remain: partial[tag]=len(remain)
    else: complete[tag]=tuple(map(str,extra))
    print(tag,"unresolved classes",len(remain),"certified",dict(cert),"nonbranch finite T",
          tuple(map(str,extra)),"(p,n,log0,log1)",ann,flush=True)
print("New complete curves and nonbranch finite T:",complete)
print("Still partial:",partial)
```
