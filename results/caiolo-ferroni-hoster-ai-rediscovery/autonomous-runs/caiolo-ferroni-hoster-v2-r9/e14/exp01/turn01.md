```python
from functools import cache
from math import comb, factorial, gcd
from fractions import Fraction
from collections import Counter
import sympy as sp

t = sp.Symbol("t")

@cache
def C(q, a, i):
    if i == 0 or i == a:
        return 1
    if i < 0 or i > a:
        return 0
    return C(q, a-1, i-1) + q**i * C(q, a-1, i)

def addW(out, p, j, weight):
    weight *= (-1)**j
    for i, v in enumerate(p):
        for s in range(j+1):
            out[i+s] += weight*v

@cache
def J(q, m, a):
    if m == 0:
        return (1,)
    p = [0]*(m+1)
    for i in range(m):
        addW(p, J(q,i,i), m-i, -C(q,a,i))
    return tuple(p)

def gamma(p):
    m = len(p)-1
    assert list(p) == list(reversed(p))
    g = []
    for i in range(m//2+1):
        g.append(p[i]-sum(v*comb(m-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)

def pencil(q,r,h,n):
    m = r-1
    f, e, b = J(q,m,m), J(q,m,n), J(q,m,h)
    return (gamma(tuple(C(q,n,m)*v-w for v,w in zip(f,e))),
            gamma(tuple(w-C(q,h,m)*v for v,w in zip(f,b))))

def direct(q,r,h,n,k):
    # Compute J_top from JW=I, then H_top from J Z(-x), without
    # using the hyperplane-minus-truncation identity.
    m = r-1
    flats = [(i,C(q,n,i),J(q,i,i)) for i in range(m)]
    flats += [(m,C(q,n,m)-k*C(q,h,m),J(q,m,m)), (m,k,J(q,m,h))]
    jt = [0]*(r+1)
    for i,count,p in flats:
        addW(jt,p,r-i,-count)
    H = jt[:]
    for i,count,p in flats:
        for j,v in enumerate(p):
            H[r-i+j] += (-1)**(r-i)*count*v
    assert H.pop() == 0
    return tuple(H)

def at(a,b,k):
    return tuple(x+k*y for x,y in zip(a,b))

def primitive(p):
    g = gcd(*p)
    return tuple(v//g for v in p) if g else tuple(p)

def poly(p):
    return sp.Poly.from_list(list(reversed(p)),gens=t,domain=sp.ZZ)

def variations(s):
    v = [x for x in s if x]
    return sum((a>0) != (b>0) for a,b in zip(v,v[1:]))

def sturm(p):
    f = poly(primitive(p))
    assert f.TC() != 0
    seq = [f, f.diff().primitive()[1]]
    while seq[-1].degree() > 0:
        q = seq[-1]
        z = -seq[-2].prem(q if q.LC()>0 else -q)
        if z.is_zero:
            break
        seq.append(z.primitive()[1])
    v = variations([int(s.LC())*(-1)**s.degree() for s in seq])
    w = variations([int(s.TC()) for s in seq])
    return int(v),int(w),int(seq[-1].degree())

def discriminant_chart(a,e):
    # z >= 0 traces the segment from a to e projectively. Independent
    # positive rescalings of a,e preserve this path.
    a,e = primitive(a),primitive(e)
    L = 2*(len(a)-1)-2
    vals = [int(poly(at(a,e,j)).discriminant()) for j in range(L+2)]
    diff, basis, coef = vals[:], [1], [0]*(L+1)
    for i in range(L+1):
        s = diff[0]*(factorial(L)//factorial(i))
        for j,v in enumerate(basis):
            coef[j] += s*v
        diff = [y-x for x,y in zip(diff,diff[1:])]
        basis = [v-i*w for v,w in zip([0]+basis,basis+[0])]
    assert sum(c*(L+1)**i for i,c in enumerate(coef)) == factorial(L)*vals[-1]
    assert coef[-1] == factorial(L)*int(poly(e).discriminant())
    return primitive(coef)

def quadratic_min(a,b,K):
    # Derivative of B(k)^2/(4 A(k) C(k)) has, after removing B(k),
    # a linear numerator.
    A,B,C0 = a
    u,v,w = b
    c = 2*v*A*C0-B*(u*C0+w*A)
    l = v*(u*C0+w*A)-2*B*u*w
    ks = {0,K}
    if l:
        f = (-c)//l
        ks.update(k for k in (f,f+1) if 0<=k<=K)
    def ratio(k):
        x,y,z = at(a,b,k)
        return Fraction(y*y,4*x*z)
    return min((ratio(k),k) for k in ks)

def run():
    totals, minratio, unresolved = Counter(), {}, []
    for r in range(5,17):
        for q in (2,3,5):
            for h in range(r,r+4):
                for n in (2*h,2*h+1):
                    key = (q,r,h,n)
                    m, d = r-1,(r-1)//2
                    K = q**(m*(n-h))
                    a,b = pencil(*key)
                    e = at(a,b,K)
                    assert gamma(direct(*key,K)) == e
                    for k in (0,K//2,K):
                        g = at(a,b,k)
                        if g[0] <= 0 or g[-1] <= 0:
                            unresolved.append((key,"degree/constant",k))
                            continue
                        v,w,s = sturm(g)
                        if v-w != d-s:
                            directH = direct(*key,k)
                            assert gamma(directH) == g
                            print("ROOT DEFICIT",key,"k",k,"H ascending",directH,
                                  "gamma",g,"Sturm",v,w,"gcd degree",s,flush=True)
                            return
                        totals["Sturm samples"] += 1
                    if min(a[0],a[-1],e[0],e[-1]) <= 0:
                        continue
                    D = discriminant_chart(a,e)
                    if D[0] and D[-1] and variations(D)==0:
                        totals["no critical parameters on closed segment"] += 1
                    else:
                        unresolved.append((key,"discriminant sign variations",variations(D)))
                    if d==2:
                        val,k = quadratic_min(a,b,K)
                        rec = (val,key,k)
                        if r not in minratio or rec < minratio[r]:
                            minratio[r] = rec
                        totals["quadratic minimum at "+("0" if k==0 else "K" if k==K else "interior")] += 1
                    if key == (2,5,5,10):
                        print("example",key,"K",K,"gamma intercept/slope",a,b,
                              "H(K)",direct(*key,K),"disc chart signs",
                              tuple((v>0)-(v<0) for v in D),flush=True)
        print("through rank",r,dict(totals),"unresolved",len(unresolved),flush=True)
    print("minimum quadratic ratios",minratio)
    print("unresolved tuples",unresolved)
run()
```
