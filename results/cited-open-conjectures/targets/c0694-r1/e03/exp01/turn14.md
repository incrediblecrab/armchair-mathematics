```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod, gcd
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Separate integrality from bounds. Seek a global signed base solution for
# each pin centralizer H which can subsequently be corrected at the pins
# by integer kernel moves. Do not require the centers to be H-invariant:
# the integrality condition here is on orbit counts, not point densities.
@lru_cache(None)
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((a,)+p for a in range(min(n,cap),0,-1)
                 for p in parts(n-a,a))

@lru_cache(None)
def gaps(n,k):
    if k==1:
        return ((n,),)
    return tuple((a,)+b for a in range(n+1) for b in gaps(n-a,k-1))

@lru_cache(None)
def z(p):
    return prod(a**m*factorial(m) for a,m in Counter(p).items())

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    return sum((-1)**sum(t<j<a for j in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,a in enumerate(b) if (t:=a-p[0])>=0 and t not in b)

P=parts(16)
even=[p for p in P if len(p)%2==0]
odd=[p for p in P if len(p)%2]
ei={p:i for i,p in enumerate(even)}
bytype={}
for p in P:
    b=tuple((p[i] if i<len(p) else 0)+15-i for i in range(16))
    if not chi(b,(2,)+(1,)*14):
        bytype.setdefault(tuple(chi(b,q) for q in even),p)
K=sp.Matrix(list(bytype)).T
assert K.cols==7

# Independent verification using the point-density cut/join equations,
# with rows from a representative of each odd class, not class totals.
Q=sp.zeros(len(odd),len(even))
for r,p in enumerate(odd):
    for i,a in enumerate(p):
        for d in range(1,a//2+1):
            t=p[:i]+p[i+1:]+(d,a-d)
            Q[r,ei[tuple(sorted(t,reverse=True))]]+=a if 2*d!=a else a//2
        for j in range(i+1,len(p)):
            b=p[j]
            t=p[:i]+p[i+1:j]+p[j+1:]+(a+b,)
            Q[r,ei[tuple(sorted(t,reverse=True))]]+=a*b
assert Q*K==sp.zeros(len(odd),7) and Q*sp.ones(len(even),1)==120*sp.ones(len(odd),1)

def inverse(p):
    return tuple(sorted(range(len(p)),key=p.__getitem__))

def cycles(p):
    unseen=set(range(len(p)))
    out=[]
    while unseen:
        j=min(unseen)
        cyc=[]
        while j in unseen:
            unseen.remove(j)
            cyc.append(j)
            j=p[j]
        out.append(cyc)
    return out

def run(mark):
    k=sum(mark)
    rr=[]
    for shifts in product(*(range(a) for a in mark)):
        r=[];off=0
        for a,b in zip(mark,shifts):
            r.extend(off+(i+b)%a for i in range(a))
            off+=a
        rr.append((r,inverse(r)))
    H=factorial(16-k)*len(rr)
    div=[0]*len(even)
    totals=[0]*len(even)
    orbits=0
    for q in permutations(range(k)):
        images=[tuple(r[q[i]] for i in ri) for r,ri in rr]
        if min(images)!=q:
            continue
        st=[ri for (r,ri),t in zip(rr,images) if t==q]
        cq=cycles(q)
        parity=(k-len(cq))%2
        for m in range(17-k):
            tails=[(p,z(p)) for p in parts(16-k-m) if
                   (parity+m+sum(p)-len(p))%2==0]
            if not tails:
                continue
            for d in gaps(m,k):
                dg=[tuple(d[j] for j in r) for r in st]
                if min(dg)!=d:
                    continue
                stab=dg.count(d)
                head=tuple(sum(1+d[j] for j in cyc) for cyc in cq)
                for tail,zz in tails:
                    i=ei[tuple(sorted(head+tail,reverse=True))]
                    sz,rem=divmod(H,stab*zz)
                    assert rem==0
                    div[i]=gcd(div[i],sz)
                    totals[i]+=sz
                    orbits+=1
    assert totals==[factorial(16)//z(p) for p in even]
    assert orbits=={5:148016,6:778870}[k]
    print("branch",mark,"gcd of H-orbit sizes computed in all",len(even),
          "even classes from",orbits,"orbits",flush=True)

    # For rational class densities f=(m+K a)/120, all H-orbit counts
    # are integers iff div[i]*f[i] is integral for every class i.
    # Eliminate a over Q exactly. The column lattice consists of integer
    # combinations of [div[i], div[i]*K[i,:]]. Its pure first-coordinate
    # subgroup is HNF[0,0] Z. Thus 120 | m*HNF[0,0] is necessary and
    # sufficient, not merely a test based on sampled primes.
    A=sp.diag(*div)*sp.ones(len(even),1).row_join(K)
    HNF=hermite_normal_form(A.T)
    assert HNF.shape==(8,8)
    d=int(HNF[0,0])
    mult=120//gcd(d,120)
    coeff=HNF.T.inv()*sp.Matrix([mult*d]+[0]*7)
    assert coeff[0]==mult
    f=sp.ones(len(even),1).row_join(K)*coeff/120
    assert all((a*x).is_Integer for a,x in zip(div,f))
    assert Q*f==mult*sp.ones(len(odd),1)
    print("unconstrained signed central-density family: exact minimum cover",
          "multiplicity",mult,"pure-coordinate lattice generator",d,
          "coefficients",list(coeff),flush=True)

    # Also impose exactly the first pin and its two forbidden cycle types.
    # Solve their rational equalities first and apply the same lattice test
    # on the remaining affine subspace with an arbitrary cover multiplicity.
    near=[(1,)*16,(3,)+(1,)*13,(2,2)+(1,)*12]
    idx=[ei[t] for t in near]
    V=sp.ones(len(even),1).row_join(K)
    L=V[idx,:].copy()
    for i in range(3):
        L[i,0]-=120*int(i==0)
    ker=L.nullspace()
    B=sp.Matrix.hstack(*ker)
    assert any(B[0,j] for j in range(B.cols))
    pivot=next(j for j in range(B.cols) if B[0,j])
    first=B[:,pivot]/B[0,pivot]
    B=sp.Matrix.hstack(first,*(B[:,j]-B[0,j]*first for j in range(B.cols)
                                if j!=pivot))
    assert list(B[0,:])==[1]+[0]*(B.cols-1)
    D=sp.diag(*div)*V*B/120
    den=int(sp.ilcm(*(a.q for a in D)))
    N=hermite_normal_form((den*D).applyfunc(int).T)
    d=int(N[0,0])
    mult=den//gcd(den,d)
    u=N.T.inv()*sp.Matrix([mult*d]+[0]*(N.cols-1))
    f=V*B*u/120
    assert all((a*x).is_Integer for a,x in zip(div,f))
    assert Q*f==mult*sp.ones(len(odd),1)
    assert [f[i] for i in idx]==[mult,0,0]
    print("with identity pinned, signed central-density family: exact minimum",
          "multiplicity",mult,"clearance denominator",den,"lattice generator",d,
          "coefficients",list(B*u),flush=True)

for mark in [(5,),(4,2)]:
    run(mark)
```
