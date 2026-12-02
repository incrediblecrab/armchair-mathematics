```python
from functools import cache
from itertools import product
from math import comb, factorial, gcd
from fractions import Fraction
from collections import Counter
import sympy as sp

@cache
def ga(n,k,s):
    if not 0 <= k <= n: return 0
    if k==0 or k==n: return 1
    return ga(n-1,k-1,s)+s**k*ga(n-1,k,s)

@cache
def span(q,i,u):
    return comb((q**i-1)//(q-1),u)-sum(ga(i,d,q)*span(q,d,u) for d in range(i))

Ds = sorted(((i,j) for i in range(4) for j in range(3) if i+j<4),key=sum)+[(3,2)]
R = [5+min(4,i+j) for i,j in Ds]

@cache
def lower(q,l):
    rows = []
    for I,(i,j) in enumerate(Ds):
        small = Counter()
        for u in range(9):
            for d in range(i+1):
                n = ga(i,d,q)*span(q,d,u)
                if n:
                    for v in range(min(8-u,(0,1,l)[j])+1):
                        k,h,m = u+v,min(4,d+min(v,2)),n*comb((0,1,l)[j],v)
                        for a in range(min(5,5+h-k)):
                            small[a,k] += m
        big = [(J,ga(i,d,q)*(l if (j,h)==(2,1) else 1))
               for J,(d,h) in enumerate(Ds[:I]) if d<=i and h<=j]
        rows.append((tuple(small.items()),big))
    return rows

xs = (0,1,2,-2,-1)
T = sp.Matrix([[x**i*(1+x)**(8-2*i) for i in range(5)] for x in xs]).inv().tolist()

@cache
def weights(p,x):
    A = [(-1)**e*sum(x**i for i in range(e+1)) for e in range(10)]
    f = {}
    for a in range(5):
        for k in range(9-a):
            f[a,k] = 1 if a+k==0 else -sum(
                ga(a,b,p)*comb(k,h)*A[a+k-b-h]*f[b,h]
                for b in range(a+1) for h in range(k+1) if b+h<a+k)
    W = {s:[((-x)**e if s==9 else 0)-A[e] for e in range(10)] for s in R}
    return {s:{(a,k):ga(5,a,p)*v*W[s][s-a-k] for (a,k),v in f.items() if a+k<s}
            for s in R},W

def gamma(p,q,l):
    H = []
    for x in xs:
        smallW,W = weights(p,x)
        v = []
        for i,(small,big) in enumerate(lower(q,l)):
            s = R[i]
            v.append(sum(m*smallW[s][ak] for ak,m in small)
                     +sum(m*W[s][s-R[j]]*v[j] for j,m in big))
        H.append(v[-1])
    g = [sum(a*b for a,b in zip(row,H)) for row in T]
    assert all(v.q==1 for v in g)
    return tuple(map(int,g))

L,t = sp.symbols("L t")
bins = [sp.Poly(sp.prod(L-2-j for j in range(k))*(720//factorial(k)),L,domain=sp.ZZ)
        for k in range(7)]
def variations(s):
    v = [1 if x>0 else -1 for x in s if x]
    return sum(i!=j for i,j in zip(v,v[1:]))

def isolate_positive(f):
    # Homogeneous Descartes subdivision in z=L/(1+L). The coefficient
    # list is for sum c[i]*z^i*(1-z)^(n-i). Dyadic bisection in z
    # avoids long continued-fraction walks near extremely small roots.
    c = list(map(int,reversed(f.primitive()[1].all_coeffs())))
    n = len(c)-1
    def ell(z): return z/(1-z)
    stack = [(Fraction(0),Fraction(1),c)]
    roots = []
    while stack:
        lo,hi,c = stack.pop()
        v = variations(c)
        if not v: continue
        if v==1 and hi<1 and (ell(hi)<=1 or ell(hi)-ell(lo)<=Fraction(1,16)):
            roots.append((ell(lo),ell(hi),1))
            continue
        z = (lo+hi)/2
        a = [(sum(c[j]*comb(n-j,i-j) for j in range(i+1))<<(n-i)) for i in range(n+1)]
        b = [(sum(c[j]*comb(j,i) for j in range(i,n+1))<<i) for i in range(n+1)]
        if not b[0]:
            mult = next(i for i,x in enumerate(b) if x)
            roots.append((ell(z),ell(z),mult))
        for low,high,child in ((lo,z,a),(z,hi,b)):
            if variations(child):
                divisor = gcd(*child)
                stack.append((low,high,[u//divisor for u in child]))
        assert z.denominator.bit_length()<500, ("unresolved multiple root",lo,hi)
    return sorted(roots)

def sturm(g):
    Q = sp.Poly.from_list(g[::-1],gens=t,domain=sp.QQ).sqf_part()
    S = Q.sturm()
    return Q.degree(),variations([f.LC()*(-1)**f.degree() for f in S]),variations([f.TC() for f in S])

def sweep(p,q):
    vals = [gamma(p,q,l) for l in range(2,10)]
    polys = []
    for v in zip(*vals):
        f = sp.Poly(0,L,domain=sp.ZZ)
        for b in bins:
            f += v[0]*b
            v = [y-x for x,y in zip(v,v[1:])]
        assert v==[0]
        polys.append(f)
    e,d,c,b,a = polys
    I,J = 12*a*e-3*b*d+c*c,72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    disc27 = 4*I**3-J**2
    roots = [isolate_positive(f) for f in (disc27,a)]
    samples = {2}
    for lo,hi,m in roots[0]+roots[1]:
        samples.update(range(max(2,lo.__floor__()-1),hi.__ceil__()+2))
    checks = []
    for l in sorted(samples):
        g = tuple(int(f.eval(l))//720 for f in polys)
        assert all(720*x==f.eval(l) for x,f in zip(g,polys))
        deg,vm,v0 = sturm(g)
        checks.append((l,deg,vm,v0))
        if vm-v0<deg: print("COUNTEREXAMPLE",p,q,l,g,deg,vm,v0,flush=True)
    return disc27.degree(),a.degree(),roots,tuple(checks)

special = set(product((2,9,64),repeat=2))|{(17,32)}
pairs = special | set(product((2,3,4,5,7,8,9,11),(2,3,4,5,7,8,9,11,13,16,17,19)))
summary = Counter()
for p,q in sorted(pairs,key=lambda z:(z not in special,z)):
    d,a,r,ch = sweep(p,q)
    info = (d,a,tuple(len(z) for z in r),all(hi<=1 and m==1 for z in r for _,hi,m in z),ch)
    summary[info] += 1
    if (p,q) in special or not info[3] or ch!=((2,4,4,0),):
        print("pair",p,q,info,"positive isolators",r,flush=True)
print("complete",len(pairs),"pairs",dict(summary),flush=True)
```
