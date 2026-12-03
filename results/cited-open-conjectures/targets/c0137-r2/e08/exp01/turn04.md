```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, gcd, prod
import sympy as s
from sympy.polys.specialpolys import dup_zz_cyclotomic_poly

x, t = s.symbols("x t")
# Turn 3's inclusive ceilings for (2*phi/2^omega, index).
limits = {
    (2,2,1,-1):(79,47760), (4,1,0,1):(16,2116),
    (4,2,0,1):(8,529), (4,2,0,2):(15,1860), (4,2,2,-1):(214,344112),
    (6,1,1,1):(138,144074), (6,1,1,2):(210,330750),
    (6,2,1,1):(69,36018), (6,2,1,2):(84,52920),
    (6,2,1,3):(97,71516), (6,2,1,4):(124,117093), (6,2,3,-1):(344,889585),
}
N = max(v[1] for v in limits.values())
phi = list(range(N+1))
omega = bytearray(N+1)
for p in range(2,N+1):
    if phi[p]==p:
        for j in range(p,N+1,p):
            phi[j] -= phi[j]//p
            omega[j] += 1
pool = [j for j in range(3,N+1) if 2*phi[j] <= 344 << omega[j]]
windows = {key:[j for j in pool if j<=M and 2*phi[j]<=H << omega[j]]
           for key,(H,M) in limits.items()}
print("class, eligible index count, largest eligible index:",
      [(k,len(v),max(v)) for k,v in windows.items()],flush=True)

@cache
def cv(n):
    # Phi_n(32), by exact division in the divisor product for 32^n-1.
    v = (1 << (5*n))-1
    den = prod(cv(int(d)) for d in s.divisors(n) if d<n)
    q,r = divmod(v,den)
    assert r==0
    return q

def cvneg(n):
    if n%2: return cv(2*n)
    if n%4: return cv(n//2)
    return cv(n)

evals = {j:(cv(j),cvneg(j)) for j in pool}
@cache
def cy(n):
    return s.Poly.from_list(dup_zz_cyclotomic_poly(n,s.ZZ),x,domain=s.ZZ)

def schur(f,num,den=1):
    p = [v*num**i*den**(len(f)-1-i) for i,v in enumerate(f)]
    while len(p)>1:
        a,b = p[-1],p[0]
        if a<=abs(b): return False
        p = [a*p[i]-b*p[-1-i] for i in range(1,len(p))]
        h = gcd(*p)
        p = [v//h for v in p]
    return True

def candidates():
    for d,a in product(range(1,4),(1,2)):
        B = [(a*comb(d,i)*5**i-1)//2**i for i in range(1,d+1)]
        for tail in product(*(range(-b,b+1) for b in B)):
            g = (a,)+tail
            if gcd(*g)!=1 or any(v**d*sum(c*(2*v)**(d-i) for i,c in enumerate(g))<=0
                                  for v in (-1,1)):
                continue
            f = [0]*(2*d+1)
            for i,c in enumerate(reversed(g)):
                for j in range(i+1):
                    f[d-i+2*j] += c*comb(i,j)
            if not schur(f,2): continue
            G = s.Poly.from_list(g,t,domain=s.ZZ)
            if G.count_roots(-s.oo,-2) or G.count_roots(2,s.oo): continue
            F = s.Poly.from_list(f[::-1],x,domain=s.ZZ)
            if not F.is_irreducible or (a==1 and F.is_cyclotomic): continue
            u = int(G.count_roots(-2,2))
            k = -1
            if u!=d:
                k = 0
                while schur(f,2**k+1,2**k): k += 1
            yield (2*d,a,u,k),g,F

@cache
def cert(n,m):
    S = cy(n)+cy(m)
    c,fs = S.factor_list()
    assert S == s.Poly(c,x)*prod(H**e for H,e in fs)
    C = s.Poly(1,x,domain=s.ZZ)
    residual = []
    for H,e in fs:
        if H.LC()==1 and H.is_cyclotomic:
            C *= H**e
        else:
            residual.append((H,e))
    assert S.exquo(C)==s.Poly(c,x)*prod(H**e for H,e in residual)
    return c,C,residual

counts = Counter()
hits = []
for key,g,F in candidates():
    counts["candidates"] += 1
    D = key[0]
    A,B = int(F.eval(32)),int(F.eval(-32))
    assert min(A,B)>0
    seen = defaultdict(list)
    rems = {}
    for j in windows[key]:
        if phi[j]<D: continue
        counts["factor-index tests"] += 1
        v,w = evals[j]
        r,b = v%A,w%B
        # A common divisor at either integer divides the resultant.
        # All exceptional even-resultant mirror pairs were covered in turn 1.
        if gcd(r,A)!=1 or gcd(b,B)!=1: continue
        counts["passed evaluation gcds"] += 1
        for i in seen.get((phi[j],(-r)%A,(-b)%B),()):
            counts["opposite at both evaluations"] += 1
            for n in (i,j):
                if n not in rems:
                    rems[n] = cy(n).rem(F)
            if not (rems[i]+rems[j]).is_zero: continue
            assert (cy(i)+cy(j)).rem(F).is_zero
            R = abs(F.resultant(cy(i)))
            assert R==abs(F.resultant(cy(j)))
            c,C,residual = cert(i,j)
            assert any(H==F for H,e in residual)
            hits.append((i,j,D))
            print("HIT",i,j,"trace",g,"R",R,"cyclotomic part",C.as_expr(),
                  "residual",c,[(H.as_expr(),e) for H,e in residual],flush=True)
            if sum(e for H,e in residual)>=2:
                print("COUNTEREXAMPLE",i,j,flush=True)
        seen[phi[j],r,b].append(j)

assert counts["candidates"]==1481
print("exact sieve counts:",dict(counts))
print("hits by degree:",sorted(Counter(D for i,j,D in hits).items()))
print("distinct hit pairs:",len({(i,j) for i,j,D in hits}))
```
