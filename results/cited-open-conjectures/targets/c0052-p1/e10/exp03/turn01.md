```python
from math import comb, factorial, gcd, prod
from functools import lru_cache, reduce
from itertools import permutations
from collections import Counter
import sympy as sp

prefixes = [(4,), (2, 2), (3, 1), (2, 1, 1)]
H, T = sp.symbols("H T")

@lru_cache(maxsize=50000)
def column(b, h):
    d = comb(b+h, h)
    return d, (d*h//(b+h) if h else 0)

@lru_cache(maxsize=512)
def states(N, cap):
    e = N % 2
    s = min(N+1, cap)
    return [(N+1-y-z, y, z) for y in range(e, s+1, 2)
            for z in range(e, s-y+1, 2)]

@lru_cache(maxsize=30000)
def edges(a, r, cap):
    N = sum(a)-1+r
    out = []
    if r <= 4:
        targets = ((a[0]+r-2*i, a[1]+r-2*j, a[2]+r-2*(r-i-j))
                   for i in range(r+1) for j in range(r-i+1))
    else:
        targets = states(N, cap)
    for b in targets:
        if min(b) < 0 or b[1]+b[2] > cap:
            continue
        hs = tuple((v+r-w)//2 for v,w in zip(a,b))
        if min(hs) < 0:
            continue
        (d,u),(e,v),(f,w) = (column(z,h) for z,h in zip(b,hs))
        k = d*e*f - d*v*w - u*e*w - u*v*f - 2*u*v*w
        assert k >= 0
        if k:
            out.append((b,k))
    return out

def insert(F, r, cap):
    G = {}
    for a,(c,d,e) in F.items():
        for b,k in edges(a,r,cap):
            row = G.get(b)
            if row is None:
                G[b] = [c*k,d*k,e*k]
            else:
                row[0] += c*k
                row[1] += d*k
                row[2] += e*k
    return G

def apply(F, word, cap):
    for r in word:
        F = insert(F,r,cap)
    return F

single = [{a:v[0] for a,v in apply({(1,0,0):(1,0,0)},w,5).items()}
          for w in prefixes]
for F,(A,B) in zip(single,[(6,2),(8,3),(10,3),(12,4)]):
    assert F == {(1,4,0):1,(1,0,4):1,(1,2,2):2+A,(3,2,0):B,(3,0,2):B}
base = {a:tuple(f[a] for f in single[:3]) for a in single[0]}

def corner(row,k):
    return row[k] if k<3 else row[1]+row[2]-row[0]

def slice_at(F,k,N,i):
    m,e = divmod(N,2)
    d = m-i
    s = [corner(F.get((2*i+1-e,2*j+e,2*(d-j)+e),(0,0,0)),k)
         for j in range(d+1)]
    assert s == s[::-1] and min(s)>=0
    return s

def gamma(s):
    d = len(s)-1
    g = []
    for j in range(d//2+1):
        g.append(s[j]-sum(v*comb(d-2*k,j-k) for k,v in enumerate(g)))
    return g

def primitive(v):
    while v and v[-1]==0:
        v.pop()
    if not v:
        return []
    a = gcd(*v)
    return [x//a for x in v]

def negrem(p,q):
    r = p[:]
    while len(r)>=len(q):
        k = len(r)-len(q)
        a,b = abs(q[-1]), r[-1]*(1 if q[-1]>0 else -1)
        g = gcd(a,b)
        r = [x*(a//g) for x in r]
        for j,y in enumerate(q):
            r[k+j] -= (b//g)*y
        r = primitive(r)
    return [-x for x in r]

def variations(v):
    s = [x>0 for x in v if x]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(g):
    p = primitive(list(g))
    q = primitive([j*p[j] for j in range(1,len(p))])
    seq = [p]
    while q:
        seq.append(q)
        p,q = q,negrem(p,q)
    return (variations([v[-1]*(-1)**(len(v)-1) for v in seq]),
            variations([v[0] for v in seq]),len(seq[-1])-1)

def certify(s,word,i):
    if not any(s):
        return "zero",0
    g = gamma(s)
    if g[0]>0 and g[-1]>0:
        a,b,gcddeg = sturm(g)
        if a-b == len(g)-1 and gcddeg==0:
            return "simple negative",len(s)-1
    P = sp.Poly.from_list(list(reversed(s)),T,domain=sp.ZZ)
    factors = P.sqf_list()[1]
    real = sum(m*f.count_roots(-sp.oo,sp.oo) for f,m in factors)
    if real < P.degree():
        print("COUNTEREXAMPLE:",word,"i",i,"slice ascending",s,
              "degree",P.degree(),"real roots with multiplicity",real,
              "square-free factors",factors,flush=True)
        raise SystemExit
    return "all real (fallback)",P.degree()

def suffix(n):
    return (2*n,1,6*n+1,2)

def octics(n):
    F = apply(base,suffix(n),16)
    return [slice_at(F,k,8*n+8,4*n-4) for k in range(4)]

data = {n:octics(n) for n in list(range(1,50))+[73]}
small = Counter()
for n in range(1,8):
    for k,s in enumerate(data[n]):
        small[certify(s,prefixes[k]+suffix(n),4*n-4)] += 1
print("Direct n=1..7:",dict(small))
print("n=1 ascending Gamma and Sturm (V(-inf),V(0),gcd degree):")
for k,s in enumerate(data[1]):
    print(prefixes[k],gamma(s),sturm(gamma(s)))
print(flush=True)

# H=n-8.  Interpolate all entries with one constant denominator, 40!.
one = sp.Poly(1,H,domain=sp.ZZ)
hpoly = sp.Poly(H,H,domain=sp.ZZ)
fall = one
basis = []
for j in range(41):
    basis.append(fall.mul_ground(factorial(40)//factorial(j)))
    fall *= hpoly-j

def interpolate(vals):
    P = sp.Poly(0,H,domain=sp.ZZ)
    for b in basis:
        if vals[0]:
            P += b.mul_ground(vals[0])
        vals = [y-x for x,y in zip(vals,vals[1:])]
    return P

def isolate_nonnegative(P):
    assert not P.is_zero
    P = P.primitive()[1]
    v = variations(P.all_coeffs())
    if not v and P.TC()!=0:
        return v,[]
    return v,P.intervals(inf=0,eps=sp.Rational(1,8))

for k,pre in enumerate(prefixes):
    G = [gamma(data[n][k]) for n in range(8,49)]
    polys = [interpolate(list(vals)) for vals in zip(*G)]
    for n in (49,73):
        assert [p.eval(n-8) for p in polys] == [
            factorial(40)*v for v in gamma(data[n][k])]
    content = reduce(sp.gcd,polys)
    e,d,c,b,a = [p.exquo(content) for p in polys]
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    disc27 = 4*I**3-J**2
    print(pre,"Gamma coefficient degrees",[p.degree() for p in polys],flush=True)
    if disc27.is_zero:
        print("IDENTICALLY REPEATED generic Gamma; needs square-free split",flush=True)
        continue
    # Nonzero discriminant proves that the primitive quartic is a single
    # square-free block of multiplicity one, so no pairwise resultants remain.
    tests = {0}
    for name,p in (("content",content),("Gamma LC",a),("Gamma constant",e),
                   ("27*quartic discriminant",disc27)):
        v,roots = isolate_nonnegative(p)
        print(" ",name,"degree",p.degree(),"Descartes variations",v,
              "isolated roots H>=0",roots,flush=True)
        for (lo,hi),mult in roots:
            tests.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
    for h in sorted(tests):
        n = h+8
        s = data[n][k] if n in data else octics(n)[k]
        print("  representative/exception n",n,certify(s,pre+suffix(n),4*n-4),
              "Gamma Sturm",sturm(gamma(s)) if s[0] else None,flush=True)

edges.cache_clear()
stats = Counter()
root_total = 0
def tree_total(word):
    p,v = 0,1
    for r in word:
        p += r
        v *= comb(p+r,r)
    q,rem = divmod(v,p+1)
    assert rem==0
    return q

def finite(F,used,left):
    global root_total
    if left:
        for j,r in enumerate(left):
            finite(insert(F,r,38),used+(r,),left[:j]+left[j+1:])
        return
    F = insert(F,2,38)
    for k,pre in enumerate(prefixes):
        word = pre+used+(2,)
        assert sum(corner(v,k) for v in F.values())==tree_total(word)
        for i in range(11):
            s = slice_at(F,k,37,i)
            label,count = certify(s,word,i)
            stats[label] += 1
            root_total += count

finite(base,(),(1,2,4,8,16))
print("Finite suffix screen:",dict(stats),"slice roots with multiplicity",root_total)
```
