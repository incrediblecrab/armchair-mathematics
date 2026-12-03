```python
from collections import Counter
from functools import cache
from itertools import product
from math import factorial, gcd
from time import monotonic
import sympy as sp

# A possible induction inequality: after a doubleton, do all POSITIVE
# reweightings of the three root-child cases still give an interlacing pair?
# For ascending rows E,O use H(s)=E(s^2)+s O(s^2). Strict Hurwitz stability
# after stripping the forced power of s is sufficient by Hermite-Biehler.
# Test all weights at once by extracting the coefficients of its Hurwitz minors.

@cache
def words(n):
    if n==0:
        return ((),)
    return tuple(w+(r,) for r in (1,2) if r<=n for w in words(n-r))

@cache
def nonroot(e,r):
    a=Counter()
    for j in range(3):
        k,l=(j+1)%3,(j+2)%3
        if r==1 and e[j]:
            h=[v+1 for v in e]
            h[j]-=2
            a[tuple(h)]+=e[j]
        if r==2:
            v=e[k]+e[l]+e[k]*e[l]
            if v:
                h=list(e)
                h[j]+=2
                a[tuple(h)]+=v
            if e[j]>=2:
                h=[v+2 for v in e]
                h[j]-=4
                a[tuple(h)]+=e[j]*(e[j]-1)//2
    return tuple(a.items())

def split(F,r):
    cases=[Counter() for _ in range(r+1)]
    for (p,a,b,c),m in F.items():
        for h,v in nonroot((a,b,c),r):
            cases[0][(p,*h)]+=m*v
        if r==1:
            cases[1][1-p,a,b+1,c]+=m
        else:
            for (i,j,k),v in nonroot((a,b,c),1):
                cases[1][1-p,i,j+1,k]+=m*v
            cases[1][1-p,a+1,b,c+1]+=m
            cases[2][p,a,b+2,c]+=m
    return cases

@cache
def state(w):
    if not w:
        return Counter({(0,0,0,0):1})
    return sum(split(state(w[:-1]),w[-1]),Counter())

def marked_cases(w):
    rows={}
    for k,F in enumerate(split(state(w[:-1]),2)):
        for (p,a,b,c),m in F.items():
            i=(a+1-p)//2
            rows.setdefault(i,Counter())[2*(b//2)+p,k]+=m
    return rows

def minors(c):
    # Leading principal minors of the ascending-coefficient Hurwitz matrix.
    # This is fraction-free elimination of the two Routh rows.
    n=len(c)-1
    if n<=0:
        return ()
    f=list(c[::2])+[0]
    g=list(c[1::2])+[0]
    ms=[g[0]]
    for k in range(2,n+1):
        den=ms[k-4] if k>=4 else 1
        if not den:
            return tuple(int(sp.Matrix(j,j,lambda a,b:
                c[2*a-b+1] if 0<=2*a-b+1<=n else 0).det()) for j in range(1,n+1))
        h=[]
        for j in range(1,max(len(f),len(g))):
            v=g[0]*(f[j] if j<len(f) else 0)-f[0]*(g[j] if j<len(g) else 0)
            q,r=divmod(v,den)
            assert not r
            h.append(q)
        ms.append(h[0])
        f,g=g,h+[0]
    return tuple(ms)

def coefficients(R):
    jmin,jmax=min(j for j,k in R),max(j for j,k in R)
    cs=[tuple(R[j,k] for k in range(3)) for j in range(jmin,jmax+1)]
    m=len(cs)-1
    if not m:
        return cs,()
    # Kronecker evaluation at (1,2^bits,2^((m+1)*bits)). A determinant
    # coefficient has absolute value <= m! * max_j(sum_k c_jk)^m.
    bits=(2*factorial(m)*max(map(sum,cs))**m+1).bit_length()
    base=1<<bits
    enc=[a+(b<<bits)+(c<<(bits*(m+1))) for a,b,c in cs]
    raw=minors(enc)
    actual=minors(list(map(sum,cs)))
    out=[]
    for j,(v,expected) in enumerate(zip(raw,actual),1):
        P={}
        for c in range(j+1):
            for b in range(m+1):
                a=v&(base-1)
                if a>=base//2: a-=base
                v=(v-a)>>bits
                if a:
                    assert b+c<=j
                    P[j-b-c,b,c]=a
        assert v==0 and sum(P.values())==expected
        out.append(P)
    return cs,out

def count(f):
    if f.is_zero: return None
    return sum(m*g.count_roots(-sp.oo,sp.oo) for g,m in f.sqf_list()[1])

def inspect(w,i,R,weights):
    t=sp.Symbol("t")
    ee,oo=[sp.Poly.from_dict({(j//2,):sum(weights[k]*R[j,k] for k in range(3))
                               for j in range(p,max(j for j,k in R)+1,2)},t,domain=sp.QQ)
           for p in (0,1)]
    polys=[f for f in (ee,oo) if not f.is_zero]
    roots=[[] for _ in polys]
    for j,(_,owners) in enumerate(sp.intervals(polys,strict=True)):
        for k,m in owners.items():
            roots[k].extend([j]*m)
    alt=lambda a,b:len(a)-len(b) in (0,1) and all(x<=y for x,y in zip(a,b)) and all(
        y<=x for y,x in zip(b,a[1:]))
    ok=all(len(a)==f.degree() for a,f in zip(roots,polys))
    if len(roots)==2:
        ok=ok and (alt(*roots) or alt(*roots[::-1]))
    s=ee+oo
    return ok,(ee.as_expr(),oo.as_expr()),roots,(s.as_expr(),count(s),s.degree())

# Validate the integer minor recurrence independently on nonsymmetric polynomials.
for c in ((1,4,9,13,19,4,1),(2,9,0,3,7,5),(3,3,6,6,1,1)):
    M=sp.Matrix(len(c)-1,len(c)-1,lambda a,b:c[2*a-b+1] if 0<=2*a-b+1<len(c) else 0)
    assert minors(c)==tuple(M[:j,:j].det() for j in range(1,len(c)))

stats=Counter()
firstneg=weightedfail=None
start=monotonic()
for n in range(2,17):
    completed=True
    for u in words(n-2):
        if monotonic()-start>245:
            completed=False
            break
        w=u+(2,)
        for i,R in marked_cases(w).items():
            if len({k for _,k in R})<2 or len({j%2 for j,k in R})<2:
                continue
            cs,Ps=coefficients(R)
            stats["mixed-case slices"]+=1
            stats["symbolic minors"]+=len(Ps)
            stats["nonzero minor coefficients"]+=sum(map(len,Ps))
            if all(P and min(P.values())>0 for P in Ps):
                stats["certified all positive weights"]+=1
                continue
            stats["coefficient criterion inconclusive"]+=1
            if firstneg is None:
                firstneg=(w,i)
                for j,P in enumerate(Ps,1):
                    neg=next(((exp,v) for exp,v in P.items() if v<0),None)
                    if neg or not P:
                        print("first inconclusive word, i, minor, negative term (or zero minor):",
                              w,i,j,neg,flush=True)
                        print("case coefficients of H, ascending after stripping s:",
                              cs,"actual pair and full Sturm:",inspect(w,i,R,(1,1,1)),flush=True)
                        break
            if weightedfail is None:
                for weights in product((0,1,4,16),repeat=3):
                    if gcd(*weights)!=1: continue
                    cm=[sum(a*b for a,b in zip(v,weights)) for v in cs]
                    while cm and not cm[-1]: cm.pop()
                    while cm and not cm[0]: cm.pop(0)
                    if len(cm)<3 or min(minors(cm))>0: continue
                    cert=inspect(w,i,R,weights)
                    if not cert[0]:
                        weightedfail=w,i,weights
                        print("WEIGHTED pair failure",weightedfail,cert,
                              "unweighted",inspect(w,i,R,(1,1,1)),flush=True)
                        break
    print("doubleton words through size",n,"completed",completed,dict(stats),flush=True)
    if not completed or weightedfail: break
```
