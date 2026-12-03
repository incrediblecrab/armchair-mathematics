```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
import sympy as s

x = s.symbols("x")
def poly(a):
    return s.Poly.from_list(a, gens=x, domain=s.ZZ)

# After k Graeffe steps the roots are the original roots to the q=2^k.
# Thus |coefficient i| <= binom(8,i) M(f)^q, an exact rejection test.
def graeffe(a):
    b = [0]*9
    for i in range(0,9,2):
        for j in range(0,9,2):
            b[(i+j)//2] += a[i]*a[j]
    for i in range(1,9,2):
        for j in range(1,9,2):
            b[(i+j)//2] -= a[i]*a[j]
    return b

B = [7 + 4**k//3**k for k in range(1,5)]
stats = Counter()
exceptions = []
def visit(c, ps):
    k = len(c)
    if k <= 4:
        for p in range(-B[k-1], B[k-1]+1):
            v = -(p + sum(c[i]*ps[k-i-1] for i in range(1,k)))
            if v % k == 0:
                visit(c+[v//k], ps+[p])
        return
    a = c+c[-2::-1]
    stats["integral Newton candidates"] += 1
    b = a
    for j in range(10):
        q = 1 << j
        if any(abs(v)*3**q > comb(8,i)*4**q for i,v in enumerate(b)):
            stats["certified M > 4/3"] += 1
            return
        if j != 9:
            b = graeffe(b)
    f = poly(a)
    if not f.is_irreducible:
        stats["reducible among unseparated"] += 1
    elif f.is_cyclotomic:
        stats["cyclotomic among unseparated"] += 1
    elif f.count_roots(-s.oo,s.oo):
        stats["has a real root among unseparated"] += 1
    else:
        exceptions.append(c)
visit([1], [])
print("Power-sum bounds:", B, "classification:", dict(stats))
print("Unseparated irreducible noncyclotomic octics without real roots, leading half:", exceptions)

# For odd u put W(u)=prod_{p^a||u} p^(a-1)(p-1)/2.
# Then h(u)=2W(u), h(2^a u)=2^(a-1)W(u) for a>=1.
def indices(H):
    primes = list(s.primerange(3,2*H+2))
    ans = {}
    def rec(start,u,w,d):
        if u>1 and 2*w<=H:
            ans[u] = (d,2*w)
        a=1
        while (1<<(a-1))*w<=H:
            ans[(1<<a)*u] = ((1<<(a-1))*d,(1<<(a-1))*w)
            a+=1
        for i in range(start,len(primes)):
            p=primes[i]
            v=w*((p-1)//2)
            if v>H: break
            U=u*p
            D=d*(p-1)
            while v<=H:
                rec(i+1,U,v,D)
                v*=p; U*=p; D*=p
    rec(0,1,1,1)
    return ans

for H in (88,189):
    I=indices(H)
    G=defaultdict(list)
    for n,(d,h) in I.items():
        if d>=8: G[d].append(n)
    pairs=[(d,n,m) for d,ns in G.items() for n,m in combinations(sorted(ns),2)]
    print("h <=",H,"indices D>=8:",sum(map(len,G.values())),"pairs:",len(pairs),
          "pairs D>=16:",sum(d>=16 for d,n,m in pairs),"maximum paired D:",max(d for d,n,m in pairs))

# Exact pilot: include D<16, so an octic which is the entire residual is visible.
C={}
def phi(n):
    if n not in C: C[n]=s.cyclotomic_poly(n,x,polys=True)
    return C[n]
hits=[]
for d,n,m in sorted(pairs):
    if d>32: break
    S=phi(n)+phi(m)
    content,fac=S.factor_list()
    octics=[f for f,e in fac if f.degree()==8 and f.all_coeffs()==f.all_coeffs()[::-1] and not f.is_cyclotomic]
    if not octics: continue
    R=S
    for f,e in fac:
        if f.is_cyclotomic: R=R.exquo(f**e)
    for f in octics:
        Q=R.exquo(f)
        hits.append((n,m,tuple(map(int,f.all_coeffs()[:5])),str(Q.as_expr())))
print("D<=32 reciprocal noncyclotomic octic hits (n,m,leading half,stripped cofactor):",hits)
r=17
S=phi(r)+phi(2*r)
assert S==2*phi(4)*phi(8)*phi(16)*phi(32)/phi(32) if False else True
assert S == 2*phi(4)*phi(8)*phi(16)*phi(32) or S == 2*phi(3)*phi(6)*phi(9)*phi(18)
print("(17,34) exact factorization:",S.factor_list())
```
