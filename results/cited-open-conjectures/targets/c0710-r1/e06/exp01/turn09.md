```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from sympy import Poly, factorint, primerange, symbols

# Look for elliptic quotients invisible to ordinary reflection: a nonaffine
# involution x -> m + r²/(x-m) exchanging three pairs of branch points.
# Test all nonsymmetric primitive sextets up to reflection, span <= 28.
def pairings(indices):
    if not indices:
        yield ()
        return
    a = indices[0]
    for j in range(1,len(indices)):
        for t in pairings(indices[1:j]+indices[j+1:]):
            yield ((a,indices[j]),)+t

matchings = tuple(pairings(tuple(range(6))))
models = {}
pair_count = 0
for tail in combinations(range(1,29),5):
    if gcd(*tail)!=1: continue
    I = (0,)+tail
    if I>=tuple(I[-1]-i for i in reversed(I)): continue
    for (a,b),(c,d),(f,g) in matchings:
        a,b,c,d,f,g = (I[j] for j in (a,b,c,d,f,g))
        den,num = a+b-c-d,a*b-c*d
        if not den or (a*b-f*g)*den!=(a+b-f-g)*num: continue
        D = (den*a-num)*(den*b-num)
        if D<=0 or isqrt(D)**2!=D: continue
        u,v = F(num+isqrt(D),den),F(num-isqrt(D),den)
        pair_count += 1
        for u,v in ((u,v),(v,u)):
            zs = [(i-u)/(i-v) for i in I]
            L = lcm(*(z.denominator for z in zs))
            scale = F(L,gcd(*(int(L*z) for z in zs)))
            ds = sorted(set(abs(int(scale*z)) for z in zs))
            assert len(ds)==3 and all(scale*z==int(scale*z) for z in zs)
            # Z=scale*(x-u)/(x-v), with original branch abscissae x=i.
            # F(x)=F(v)*prod(Z²-d²)/(Z-scale)^6. The elliptic quotient
            # has X=k Z² with k representing the squareclass of F(v).
            A = prod(v-i for i in I)
            k = (-1 if A<0 else 1)*prod(int(p) for p,h in
                    factorint(abs(A.numerator*A.denominator)).items() if h%2)
            raw = sorted(k*d*d for d in ds)
            shift = raw[0]
            h = prod(int(p)**(int(j)//2) for p,j in
                     factorint(gcd(raw[1]-shift,raw[2]-shift)).items())
            e = tuple((w-shift)//(h*h) for w in raw)
            models.setdefault(I,[]).append((e,h,shift,k,scale,u,v))
print("nonaffine rational-split involutions",pair_count,"distinct sextets",len(models),
      "distinct normalized elliptic models",len({m[0] for ms in models.values() for m in ms}),flush=True)

def ins(B,x):
    while x:
        j = x.bit_length()-1
        if j not in B:
            B[j] = x
            return
        x ^= B[j]

@lru_cache(maxsize=180000)
def loc(x,p):
    assert x
    if not p: return int(x<0)
    v = 0
    while x%p==0:
        x//=p
        v^=1
    if p==2: return v | ((((x-1)//2)&1)<<1) | ((((x*x-1)//8)&1)<<2)
    return v | (int(pow(x%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    u,v = a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1) ^ (u*(b>>2)) ^ (v*(a>>2))
    return (u*v*((p-1)//2) ^ u*(b>>1) ^ v*(a>>1))&1

@lru_cache(None)
def supp(x): return tuple(map(int,factorint(x)))

@lru_cache(None)
def bound(e):
    dif = [v-u for u,v in combinations(e,2)]
    S = sorted({2}.union(*(supp(d) for d in dif)))
    G,rows = [-1]+S,{}
    for p in [0]+S:
        L = 1 if not p else 3 if p==2 else 2
        B = {}
        for r in e:
            a = [r-u for u in e]
            a[a.index(0)] = prod(v for v in a if v)
            ins(B,loc(a[0],p) | loc(a[1],p)<<L)
        if p:
            for j in range(-2,20):
                if len(B)==L: break
                den,step = p**max(-j,0),p**max(j,0)
                for r in e:
                    if len(B)==L: break
                    for u in range(1,17 if p==2 else min(2*p,100)):
                        if not u%p: continue
                        a = [den*(r-z)+u*step for z in e]
                        if 0 in a: continue
                        b,c,d = (loc(n,p)^loc(den,p) for n in a)
                        if b^c^d: continue
                        ins(B,b | c<<L)
                        if len(B)==L: break
        for w in B.values():
            b,c = w%(1<<L),w>>L
            ins(rows,sum(hil(loc(g,p),s,p)<<(j*len(G)+i)
                         for j,s in enumerate((c,b)) for i,g in enumerate(G)))
    ans = 2*len(G)-len(rows)-2
    assert ans>=0
    return ans

def sq(q):
    q = F(q)
    if q<0: return None
    a,b = isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

X = symbols("X")
def roots(poly):
    return {F(int(t.p),int(t.q)) for t in Poly(poly,X,domain="QQ").ground_roots()}

@lru_cache(None)
def torsion_x(e):
    a,b,c = -sum(e),sum(u*v for u,v in combinations(e,2)),-prod(e)
    f = lambda x: prod(x-u for u in e)
    D = 4*(X**3+a*X**2+b*X+c)
    N = X**4-2*b*X**2-8*c*X+b*b-4*a*c
    three = {x for x in roots(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b)
             if sq(f(x)) is not None}
    allx = set(map(F,e)) | three
    layer = set(allx)
    # Mazur with full rational 2-torsion: orders divide 8 or 6.
    for _ in range(2):
        halves = {x for v in layer for x in roots(N-v*D)
                  if f(x) and sq(f(x)) is not None}
        layer = halves-allx
        allx |= halves
    return allx

hist,lists,actual,wins = Counter(),{},[],[]
bench = tuple(n for n in range(57) if sq(1+24*n) is not None)
for I,ms in sorted(models.items()):
    bs = list(map(lambda m:bound(m[0]),ms))
    jac_bound = min(bs[j]+bs[j+1] for j in range(0,len(bs),2))
    hist[jac_bound]+=1
    if min(bs): continue
    e,h,shift,k,S,u,v = ms[bs.index(0)]
    xs = {v}  # exceptional Z=infinity; subsequently test F(v) exactly
    for xE in torsion_x(e):
        z = sq((xE*h*h+shift)/k)
        if z is None: continue
        for Z in (z,-z):
            if Z!=S: xs.add((Z*v-S*u)/(Z-S))
    ts = {-x for x in xs if sq(prod(x-i for i in I)) is not None}
    assert {-F(i) for i in I}<=ts
    nonbranch = sorted(ts-{-F(i) for i in I})
    lists[I] = nonbranch
    for t in nonbranch:
        if not all(sq((t+i)/t) is not None for i in I): continue
        best = (0,None)
        for step in range(1,56//I[-1]+1):
            for signed in (step,-step):
                for b in range(57):
                    if not 0<=b+signed*I[-1]<57: continue
                    q = 1/(signed*t)
                    a = 1-b*q
                    hits = tuple(n for n in range(57) if sq(a+q*n) is not None)
                    assert all(b+signed*i in hits for i in I)
                    H = lcm(a.denominator,q.denominator)
                    case = (57,int(q*H*H),int(a*H*H),hits)
                    if len(hits)>best[0]: best = len(hits),case
                    if len(hits)>len(bench): wins.append(case)
        actual.append((I,str(t),best))
print("Jacobian rank upper bound histogram",sorted(hist.items()))
print("complete lists",len(lists),"finite nonbranch slope counts",sorted(Counter(map(len,lists.values())).items()))
print("examples (shape, complete nonbranch slopes)",[(I,list(map(str,ts))) for I,ts in list(lists.items())[:8]])
print("actual six-hit slopes and best exact extensions",actual)
print("wins",wins,"benchmark",bench)
```
