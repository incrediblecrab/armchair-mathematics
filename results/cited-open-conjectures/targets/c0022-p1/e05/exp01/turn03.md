```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt, prod
import sympy as S

# Extend the lift search to field-based classical folds. The bound is on
# fold valency, not on fold order, cover order, t, or eigenvalue degree.
KMAX = 4096
qs = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16)
bases = {}

def bracket(i, b):
    return (b**i - 1)//(b - 1)

def add(label, m, b, alpha, beta):
    g = [bracket(i, b) for i in range(m+1)]
    B = tuple((g[m]-g[i])*(beta-alpha*g[i]) for i in range(m))
    if B[0] > KMAX:
        return False
    C = (0,) + tuple(g[i]*(1+alpha*g[i-1]) for i in range(1, m+1))
    assert min(B) > 0 and min(C[1:]) == 1
    assert min(B[0]-v-w for v,w in zip(B+(0,), C)) >= 0
    bases.setdefault((B,C),label)
    return True

for m in (4,5,6):
    for q in qs:
        for beta in sorted({1,q,q*q} | (
                {isqrt(q),q*isqrt(q)} if isqrt(q)**2 == q else set())):
            add(("dual polar",m,q,beta),m,q,0,beta)
        s = m
        while add(("Grassmann",m,q,m+s),m,q,q,q*bracket(s,q)):
            s += 1
        s = m
        while add(("bilinear forms",m,q,s),m,q,q-1,q**s-1):
            s += 1
        add(("Hermitian forms",m,q),m,-q,-q-1,-(-q)**m-1)

x = S.symbols("x")
X = S.Poly(x,x,domain=S.ZZ)
ONE = X**0

def jac(b,c):
    return (tuple(b[0]-v-w for v,w in zip(b,c)),
            tuple(v*w for v,w in zip(b,c[1:])))

def determinant(T):
    a,e = T
    f,g = ONE,X-a[0]
    for v,w in zip(a[1:],e):
        f,g = g,(X-v)*g-w*f
    return g

def tails(T):
    return T[0][1:],T[1][1:]

def leading(T,z,D):
    a,e = T
    p = [1,z-D*a[0]]
    dd = D*D
    for v,w in zip(a[1:],e):
        p.append((z-D*v)*p[-1]-dd*w*p[-2])
    return p

def above(p):
    s = [a>0 for a in p if a]
    return sum(a!=b for a,b in zip(s,s[1:]))

def isolate(H,T,k,D):
    lo,hi = -k*D-1,k*D
    while hi-lo>1:
        z=(lo+hi)//2
        if above(leading(H,z,D)):
            lo=z
        else:
            hi=z
    pl,pu=leading(H,lo,D),leading(H,hi,D)
    if above(leading(T,lo,D))!=2 or above(leading(T,hi,D))!=1:
        return None
    if pu[-1]==0:
        lo,pl=hi,pu
    return lo,hi,pl,pu

def signs(H,T,B,d,r):
    J=(d-1)//2
    exact_zeros=set()
    bits=30
    while True:
        D=1<<bits
        iso=isolate(H,T,B[0],D)
        if iso is None or min(iso[2][:J+1])<=0:
            bits*=2
            continue
        lo,hi,L,U=iso
        den=[1]
        for b in B[:J]:
            den.append(den[-1]*D*b)
        out={}
        unresolved=[]
        for j in range(2,J+1):
            for h in (0,1):
                key=j,h
                if key in exact_zeros:
                    out[key]=0
                    continue
                A=(d-j)**2
                E=(d-h)**2
                C=(A-E)*(r-1)*den[j]
                # den[h] divides den[j]. Leading Jacobi determinants
                # are increasing above the largest root of each minor.
                v=A*(den[j]//den[h])
                low=C+v*L[h]-E*U[j]
                high=C+v*U[h]-E*L[j]
                if low>0 or high<0 or low==high==0:
                    out[key]=(low>0)-(high<0)
                else:
                    unresolved.append(key)
        if not unresolved:
            return out,(lo,hi,D)
        if bits>=60:
            f=determinant(H)
            for j,h in unresolved:
                A,E=(d-j)**2,(d-h)**2
                vj=determinant((H[0][:j],H[1][:j-1]))
                vh=ONE if h==0 else X
                P=((A-E)*(r-1)*prod(B[:j])*ONE
                   +A*(prod(B[:j])//prod(B[:h]))*vh-E*vj)
                g=f.gcd(P)
                if g.degree()>0 and g.count_roots(S.Rational(lo,D),S.Rational(hi,D)):
                    exact_zeros.add((j,h))
        bits*=2

@lru_cache(None)
def fold_factors(F):
    return tuple(h for h,n in F.factor_list()[1])

def full_multiplicities(T,H,F,N):
    # At every simple full root lambda, multiplicity =
    # N * det(lambda I - T[1:,1:]) / char_T'(lambda).
    f=determinant(H)
    P=F*f
    assert P==determinant(T)
    G=N*determinant(tails(T))
    dp=P.diff()
    hs=[h for h,n in f.factor_list()[1]]+list(fold_factors(F))
    result=[]
    for h in hs:
        num,den=G.rem(h),dp.rem(h)
        assert not den.is_zero
        v,rem=divmod(int(num.LC()),int(den.LC()))
        if rem or v<1 or num!=v*den:
            return None
        result.append((h.as_expr(),v))
    assert sum(S.degree(h,x)*v for h,v in result)==N
    return result

counts=defaultdict(Counter)
examples={}
survivors=[]
for (B,C),label in bases.items():
    m=len(B)
    fold=jac(B+(0,),C)
    ba,be=fold
    if not any(ba):
        continue  # Any graph cover of a bipartite graph is bipartite.
    F=determinant(fold)
    layers=[1]
    for b,c in zip(B,C[1:]):
        n,rem=divmod(layers[-1]*b,c)
        assert rem==0
        layers.append(n)
    for d in (2*m,2*m+1):
        if d<=8:
            continue
        for r in range(2,1+d*d//(4*d-4)):
            if r*(d-2)**2<=(r-1)*d*d:
                continue
            if d%2:
                ts=range(C[-1],1+min(ba[-1],B[-1])//(r-1))
            else:
                ts=() if C[-1]%r else (C[-1]//r,)
            for t in ts:
                b=B+((r-1)*t,)+(C[::-1] if d%2 else C[-2::-1])
                c=(C+(t,) if d%2 else C[:-1]+(t,))+B[::-1]
                if any(v<w for v,w in zip(b,b[1:])) or any(v>w for v,w in zip(c,c[1:])):
                    continue
                T=jac(b,c)
                if min(T[0])<0 or not any(T[0]):
                    continue
                H=(ba[:-1]+(ba[-1]-r*t,),be) if d%2 else (ba[:-1],be[:-1])
                s,I=signs(H,T,B,d,r)
                z=counts[label[0],d,r]
                z["arrays"]+=1
                z["interiors"]+=len(s)//2
                z["beat d"]+=sum(v>0 for (j,h),v in s.items() if h==0)
                z["beat d-1"]+=sum(v>0 for (j,h),v in s.items() if h==1)
                wins=[d-j for j in range(2,(d-1)//2+1) if s[j,0]==s[j,1]==1]
                if wins:
                    z["reversals"]+=1
                    N=r*sum(layers)
                    mu=full_multiplicities(T,H,F,N)
                    examples.setdefault(label[0],(label,d,r,t,N,wins,I))
                    if mu is not None:
                        z["passed"]+=1
                        survivors.append((label,d,r,t,b,c,N,wins,mu))
print("Valency cap:",KMAX,"distinct fold arrays:",len(bases))
for key,z in sorted(counts.items()):
    print(key,dict(z))
print("Totals:",dict(sum(counts.values(),Counter())))
for name,row in sorted(examples.items()):
    print("First formal reversal by family (root interval lo,hi,den):",row)
print("Reversals with integral full multiplicities:",len(survivors))
for row in survivors[:20]:
    print(row)
```
