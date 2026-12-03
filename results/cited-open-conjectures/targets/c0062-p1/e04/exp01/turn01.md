```python
from itertools import permutations, product, accumulate
from collections import Counter, defaultdict
from functools import cache
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

R, q, t = ring("q,t", ZZ)
lam, mu, delta = (6,4,2,0), (4,3,3,2), (3,2,1,0)
def dominates(a,b):
    return all(x >= y for x,y in zip(accumulate(a),accumulate(b)))
I = sorted((a for a in product(range(7), repeat=4)
            if sum(a)==12 and a==tuple(sorted(a,reverse=True))
            and dominates(lam,a) and dominates(a,mu)), reverse=True)
assert I[0]==lam and I[-1]==mu
def sign_to_desc(a):
    return (-1)**sum(a[i]<a[j] for i in range(len(a)) for j in range(i+1,len(a)))
def eig(a):
    return sum((q**x*t**y for x,y in zip(a,delta)),R.zero)

# At row eta extract x^(eta+delta) after multiplying by the Vandermonde.
# L is the monomial-to-Schur matrix; O is the first Macdonald operator
# in monomial input and Schur output coordinates.
J, JS = {}, {}
E = eig(lam)
for eta in I:
    L, O = Counter(), defaultdict(lambda:R.zero)
    for p in permutations(delta):
        b = tuple(x+y-z for x,y,z in zip(eta,delta,p))
        nu = tuple(sorted(b,reverse=True))
        if nu!=eta and nu not in J:
            continue
        sg = sign_to_desc(p)
        L[nu] += sg
        O[nu] += sg*sum((q**x*t**y for x,y in zip(b,p)),R.zero)
    assert L[eta]==1 and O[eta]==eig(eta)
    if eta==lam:
        z = R.one
        for i,row in enumerate(lam):
            for col in range(1,row+1):
                z *= 1-q**(row-col)*t**(1+sum(a>=col for a in lam[i+1:]))
    else:
        z = sum(((O[nu]-E*L[nu])*c for nu,c in J.items()), R.zero)
        z = z.exquo(E-eig(eta))
    J[eta] = z
    JS[eta] = sum((c*L[nu] for nu,c in J.items()),R.zero)

# Hall-Littlewood P: antisymmetrize x^nu * product_(i<j)(x_i-t*x_j)
# and divide by Vandermonde and the stabilizer t-factorial (zeros included).
pairs = [(i,j) for i in range(4) for j in range(i+1,4)]
H = {}
for nu in I:
    numer = defaultdict(lambda:R.zero)
    for bits in product(range(2),repeat=6):
        a = list(nu)
        for pair,bit in zip(pairs,bits):
            a[pair[bit]] += 1
        if len(set(a))!=4:
            continue
        eta = tuple(x-y for x,y in zip(sorted(a,reverse=True),delta))
        numer[eta] += sign_to_desc(a)*(-t)**sum(bits)
    den = R.one
    for m in Counter(nu).values():
        for j in range(1,m+1):
            den *= sum((t**s for s in range(j)), R.zero)
    H[nu] = {eta:v.exquo(den) for eta,v in numer.items() if eta in JS}
    assert H[nu][nu]==1
rem = JS.copy()
for nu in I:
    A = rem[nu]
    for eta,v in H[nu].items():
        rem[eta] -= A*v
assert not any(rem.values()) and A
terms = sorted((i,j,int(v)) for (i,j),v in A.items())
B = max(j for i,j,v in terms)
Q = max(i for i,j,v in terms)
print("interval size, q degree, t degree, nonzero terms, negative terms:",
      len(I), Q, B, len(terms), sum(v<0 for i,j,v in terms))
print("A rows as (q degree, initial t degree, consecutive coefficients):")
for i in sorted({i for i,j,v in terms}):
    row = {j:v for a,j,v in terms if a==i}
    print(i,min(row),[row.get(j,0) for j in range(min(row),max(row)+1)])

@cache
def coeffs(k):
    top = max(k*i+j for i,j,v in terms)
    a = [0]*(top+14)
    for i,j,v in terms:
        a[k*i+j] += v
    for _ in range(12):
        a = list(accumulate(a))
    D = 22*k+15
    assert a[D]==1 and not any(a[D+1:]), (k,D,a[D:])
    return a[:D+1]

def value(k,d):
    a=coeffs(k)
    return a[d] if 0<=d<len(a) else 0
def binomial_sum(k,d):
    return sum(v*comb(d-k*i-j+11,11) for i,j,v in terms if k*i+j<=d)

neg,finite = [],Counter()
for k in range(1,B+1):
    a = coeffs(k)
    supp = [d for d,c in enumerate(a) if c]
    finite["positive"] += sum(c>0 for c in a)
    finite["internal zero"] += supp[-1]-supp[0]+1-len(supp)
    finite["proposed band positive"] += sum(c>0 for c in a[:20*k+16])
    neg.extend((k,d,c) for d,c in enumerate(a) if c<0)
    if k in (1,2,3,10,B):
        d = 20*k+15
        assert a[d]==binomial_sum(k,d)
        print("k, support endpoints, first coefficient, value at deficit 2k:",
              k,(supp[0],supp[-1]),a[supp[0]],a[d])
print("finite:",dict(finite),"negatives:",len(neg),neg[:3])

# Every chamber polynomial has total degree <=11. For s<B fix s and
# set k=B+1+x. Otherwise set s=B+x, k=s+1+y, so x,y are independent.
# Forward differences at zero are its coefficients in the binomial basis.
def newton(a):
    out=[]
    while a:
        out.append(a[0])
        a=[y-x for x,y in zip(a,a[1:])]
    return out
stats=Counter()
bad=[]
def record(c,where):
    stats[(c>0)-(c<0)] += 1
    if c<0:
        bad.append((where,c))
assert B>=15 and Q==22
for h in range(23):
    for s in range(B):
        ds = newton([value(B+1+x,h*(B+1+x)+s) for x in range(13)])
        assert ds[12]==0
        for u,c in enumerate(ds[:12]):
            record(c,("fixed",h,s,u))
    grid = [newton([value(B+1+x+y,h*(B+1+x+y)+B+x)
                    for y in range(13)]) for x in range(13)]
    for v in range(13):
        for u,c in enumerate(newton([row[v] for row in grid])):
            if u+v>11:
                assert c==0
            else:
                record(c,("wide",h,u,v))
print("Newton counts by sign:",dict(stats),"first negative differences:",bad[:12])
if not bad and not neg:
    print("CERTIFIED nonnegative in every degree for every integer k>=1.")
elif bad:
    print("Negative differences alone are inconclusive; chambers requiring refinement:",
          sorted({w[:3] if w[0]=='fixed' else w[:2] for w,c in bad}))
```
