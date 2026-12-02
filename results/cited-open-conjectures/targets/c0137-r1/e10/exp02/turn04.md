```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import gcd
import sympy as s

x = s.symbols("x")

# Mann's theorem: within any irredundant signed relation of length <= 6,
# ratios of the unsigned odd-order roots have order dividing 15.
# Compute the possible signed term counts of zero sums of up to six terms
# in mu_15. Use two half-sums, represented in Z[x]/Phi_15.
def add(a,b):
    return tuple(i+j for i,j in zip(a,b))
def neg(a):
    return tuple(-i for i in a)

C = s.Poly(s.cyclotomic_poly(15,x),x)
unsigned = []
for j in range(15):
    f = s.Poly(x**j,x).rem(C)
    unsigned.append(tuple(int(f.nth(i)) for i in range(8)))
terms = [(r,1) for r in unsigned]+[(neg(r),-1) for r in unsigned]
zero = (0,)*8
half = []
for m in range(4):
    sums = {}
    for chunk in combinations_with_replacement(terms,m):
        v, aug = zero, 0
        for r,sign in chunk:
            v, aug = add(v,r), aug+sign
        sums.setdefault(v,set()).add(aug)
    half.append(sums)
aug = {}
for m in range(2,7):
    a,b = half[m//2],half[(m+1)//2]
    aug[m] = sorted({i+j for v,ii in a.items() for i in ii
                     for j in b.get(neg(v),())})
print("signed counts for zero sums in mu_15:",aug)
# A nonminimal subrelation can be partitioned into minimal ones and each
# minimal relation independently normalized into mu_15, preserving signs.
ds = {i+j for m in (2,3,4) for i in aug[m] for j in aug[8-m]}
print("possible signed counts for decomposable length eight:",sorted(ds))
assert not ds.intersection({4,-4})

# Write E=N/((1-Y^p)(1-Y^q)), a=(p+1)/2, b=(q+1)/2, u=a+b-1,
# K=2ab. N has pairs of terms Y^e+Y^(K-e) with e=0,u,a,b
# and respective signs +,+,-,-.
# For k=2d, d odd, substitute Y=-z for a primitive d-th root.
# N(-1)=+-4, so all eight signed terms are irredundant. Mann gives
# d|105 since gcd(a,b,u)=1.
#
# For 4|k the conjugation Y -> -Y isolates a unique same-parity
# binomial pair c,K-c, c one of 0,u,a,b. Y^(K-2c)=-1 and v2(K-2c)=1,
# hence k=4d with d odd. The remaining six terms, centered at c, are
# three signed differences Y^v-Y^(-v), all v odd, gcd(v1,v2,v3)=1.
# For odd l|d, some v is 0 mod l (for l prime): K-2c equals one of
# 2ab, 2(a-1)(b-1), 2a(b-1), 2b(a-1), whose two factors up to signs
# both occur among the three v's. If l divides d/gcd(d,15), Mann forces
# terms within each minimal subsum to have equal exponents mod l.
# Exactly one zero v would isolate a nonvanishing pair; two zero v's
# would isolate a singleton. This proves d|15.
ks = sorted([2*d for d in s.divisors(105)]+[4*d for d in s.divisors(15)])
print("all possible even orders before residue checks",ks)
for k in ks:
    C = s.Poly(s.cyclotomic_poly(k,x),x)
    basis = []
    f = s.Poly(1,x)
    for i in range(k):
        basis.append(tuple(int(f.nth(j)) for j in range(C.degree())))
        f = (f*s.Poly(x,x)).rem(C)
    # Include prime divisors of 2k as exceptional singleton possibilities.
    residues = [r for r in range(1,2*k,2) if gcd(r,2*k)==1 or
                (r>=5 and s.isprime(r) and (2*k)%r==0)]
    hits = []
    for ip,p in enumerate(residues):
        a=(p+1)//2
        for q in residues[ip:]:
            b=(q+1)//2
            es=(0,a+b-1,a,b)
            K=2*a*b
            signs=(1,1,-1,-1)
            assert abs(sum(sg*((-1)**e+(-1)**(K-e)) for sg,e in zip(signs,es)))==4
            if k%4==0:
                c, = [e for idx,e in enumerate(es)
                      if all((e-v)%2 for j,v in enumerate(es) if j!=idx)]
                assert (K-2*c)%4==2
            if p==q and gcd(p,2*k)>1:
                continue
            plus = [basis[e%k] for i in es[:2] for e in (i,K-i)]
            minus = [basis[e%k] for i in es[2:] for e in (i,K-i)]
            if all(sum(u)==sum(v) for u,v in zip(zip(*plus),zip(*minus))):
                hits.append((p,q))
    print("order",k,"unordered prime-residue hits modulo",2*k,hits)
```
