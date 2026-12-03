```python
from collections import Counter
import numpy as np
import sympy as S

# Catalogue-independent coverage check for the priority class. Enumerate a
# superset of EVERY bipartite antipodal double cover in this box. A survivor
# is called realized only when its array matches a specified construction.
NMAX, KMAX = 65536, 32
x = S.symbols("x")
def P(f): return S.Poly(f, x, domain=S.QQ)
X, one = P(x), P(1)
stats = Counter()
by_d = Counter()
survivors = []

def candidates(d,k):
    m = d//2
    if d%2==0 and k%2: return
    def extend(c,shells):
        h = len(c)
        if h<=m:
            options = (k//2,) if 2*h==d else range(c[-1],k//2+1)
            for v in options:
                z,rem = divmod(shells[-1]*(k-c[-1]),v)
                if rem: continue
                total = 2*sum(shells)+(1 if 2*h==d else 2)*z
                if total>NMAX: continue
                yield from extend(c+(v,),shells+(z,))
            return
        tail = tuple(k-c[d-i] for i in range(m+1,d+1))
        C = c+tail
        B = tuple(k-z for z in C)
        sizes = shells+tuple(shells[d-i] for i in range(m+1,d+1))
        assert all(sizes[i]*B[i]==sizes[i+1]*C[i+1] for i in range(d))
        assert C[1]==1 and B[-1]==0 and sum(sizes)<=NMAX
        yield B,C,sizes
    yield from extend((0,1),(1,k))

def intersection_test(b,c,sizes):
    d=len(b)-1
    # Number of vertices at depth j on geodesics joining fixed vertices
    # at distance h is (c1...ch)/((c1...cj)(c1...c_{h-j})).
    fac=[1]
    for v in c[1:]: fac.append(fac[-1]*v)
    if any(fac[h]%(fac[j]*fac[h-j]) for h in range(2,d+1)
           for j in range(1,h//2+1)): return False
    L=np.diag(b[:-1],1)+np.diag(c[1:],-1)
    I=np.eye(d+1,dtype=np.int64)
    old,M=I,L
    for j in range(1,d):
        v=L@M-b[j-1]*old
        if np.any(v<0) or np.any(v%c[j+1]): return False
        old,M=M,v//c[j+1]
        if np.any(M.sum(axis=1)!=sizes[j+1]): return False
    assert np.array_equal(L@M,b[d-1]*old)
    return True

def continuant(b,c,start):
    p,q=P(0),one
    for i in range(start,len(b)):
        p,q=q,X*q-(b[i-1]*c[i] if i>start else 0)*p
    return q

def spectral_test(b,c,sizes):
    # The (0,0) resolvent of L equals tail(x)/char(x). For a realized
    # graph its residue at lambda must be mult(lambda)/|V|. Check this
    # as a polynomial identity modulo each rational irreducible factor.
    n=sum(sizes)
    char=continuant(b,c,0)
    tail=continuant(b,c,1)*n
    derivative=char.diff()
    factors=char.factor_list()[1]
    total=0
    for f,exponent in factors:
        assert exponent==1
        a,g=tail.rem(f),derivative.rem(f)
        mult=a.LC()/g.LC()
        if not mult.is_Integer or mult<=0 or a!=g*mult: return None
        total+=int(mult)*f.degree()
    assert total==n
    return char,factors

def construction(b,c):
    k,d=b[0],len(b)-1
    if c==tuple(range(d+1)) and k==d:
        return f"binary cube Q_{d}"
    if d==2*k-1 and c==tuple((i+1)//2 for i in range(d+1)):
        return f"doubled Odd: containment of {k-1}- and {k}-subsets of [{d}]"
    if c==(0,1,2,3,20,21,22,23):
        return "doubled binary Golay, BCN §11.3E"
    if c==(0,1,2,6,16,20,21,22):
        return "doubled truncated binary Golay, BCN §11.3F"
    return "no realization used"

def scores(b,c,char,factors):
    d,k=len(b)-1,b[0]
    roots=char.intervals(eps=S.Rational(1,10**12))
    assert len(roots)==d+1 and roots[-1]==((k,k),1)
    (lo,hi),_=roots[-2]
    h=X-lo if lo==hi else next(f for f,_ in factors if f.count_roots(lo,hi))
    u=[one,X.mul_ground(S.Rational(1,k)).rem(h)]
    for i in range(1,d):
        u.append(((X*u[i]-c[i]*u[i-1]).mul_ground(S.Rational(1,b[i]))).rem(h))
    assert (X*u[d]-c[d]*u[d-1]).rem(h).is_zero
    assert all((u[d-i]+u[i]).rem(h).is_zero for i in range(d+1))
    def sign(v):
        nonlocal lo,hi
        v=v.rem(h)
        if not v: return 0
        while True:
            l=r=S.Integer(0)
            for coef in v.all_coeffs():
                corners=l*lo,l*hi,r*lo,r*hi
                l,r=min(corners)+coef,max(corners)+coef
            if l>0: return 1
            if r<0: return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    assert all(sign(u[i]-u[i+1])>0 for i in range(d))
    z=[one-v for v in u]
    def cmp(i,j): return sign(i*i*z[j]-j*j*z[i])
    e=d if cmp(d,d-1)>=0 else d-1
    interior=range(d//2+1,d-1)
    j=interior[0]
    for i in interior:
        if cmp(i,j)>0: j=i
    signs=tuple((cmp(i,d-1),cmp(i,d)) for i in interior)
    num,den=j*j*z[e],e*e*z[j]
    ratio=(num.eval(lo)/den.eval(lo) if lo==hi else
           (num.as_expr(),den.as_expr(),h.as_expr(),(lo,hi)))
    return j,e,ratio,signs

for d in range(7,13):
    for k in range(3,KMAX+1):
        for b,c,sizes in candidates(d,k):
            stats["monotone integral shells"]+=1
            if not intersection_test(b,c,sizes): continue
            stats["integral nonnegative intersection numbers"]+=1
            spec=spectral_test(b,c,sizes)
            if spec is None: continue
            stats["integral spectral multiplicities"]+=1
            label=construction(b,c)
            row=scores(b,c,*spec)
            survivors.append((d,k,sum(sizes),c[1:],label,*row))
            by_d[d]+=1
    print("finished d =",d,"surviving arrays =",by_d[d],flush=True)

print("Box: bipartite antipodal double covers; 7<=d<=12, 3<=k<=32, |V|<=65536")
print("Necessary-condition stages:",dict(stats))
for d,k,n,c,label,j,e,ratio,signs in survivors:
    print("d,k,n",d,k,n,"c",c,"|",label,"| best interior,endpoint,ratio",
          j,e,ratio,"| signs vs both endpoints",signs)
print("Strict reversals, including arrays without established existence:",
      sum(any(a==b==1 for a,b in row[-1]) for row in survivors))
```
