```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, isqrt, prod

n, K = 64, 2016
F = [factorial(i) for i in range(129)]
G = F[n]
mu = (32, 2) + (1,)*30
A = (12,10,9,7,6,6,4,3,3,2,1,1)
B = (13,9,9,8,6,4,4,3,3,2,2,1)

def mask(p):
    return sum(1 << (x+len(p)-1-i) for i,x in enumerate(p))

@cache
def degree(x):
    b = [i for i in range(x.bit_length()) if x >> i & 1]
    s = sum(b)-len(b)*(len(b)-1)//2
    return F[s]*prod(j-i for i,j in combinations(b,2))//prod(F[i] for i in b)

@cache
def mn(x,c):
    if not c:
        return degree(x)
    k = c[0]
    targets = (x >> k) & ~x
    ans = 0
    while targets:
        t = targets & -targets
        targets -= t
        y = x ^ t ^ (t << k)
        y >>= (y ^ (y+1)).bit_length()-1
        sign = -1 if (x & ((t << k)-t)).bit_count() & 1 else 1
        ans += sign*mn(y,c[1:])
    return ans

M, X, Y = map(mask,(mu,A,B))
dm, da, db = map(degree,(M,X,Y))
for p,x in zip((mu,A,B),(M,X,Y)):
    assert sum(p)==64 and sum(j-i for i,r in enumerate(p) for j in range(r))==0
    assert mn(x,(2,))==0
print("degrees:",dm,da,db,flush=True)

# Branch the S_63 hook (32,1^31) up to S_64 and subtract the two hooks.
# If f points are fixed and Q(t)=prod_{k>=2}(1-(-t)^k)^m_k,
# chi_mu = [t^32] Q(t)*(f*t*(1+t)^(f-2) - (1+t)^f).
# Signed Kronecker substitution: all relevant coefficients have abs < 2^72.
bits = 80
w = 1 << bits
shift = 32*bits
mod = 1 << (33*bits)
keep = mod-1
bias = (1 << (shift+bits-1)) + (1 << (shift-1))
filters = []
for f in range(65):
    v = -(1+w)**f
    if f:
        v += f*w*pow(1+w,f-2,mod)
    filters.append(v & keep)

def hookchar(q,f):
    return (((q*filters[f]+bias) >> shift) & (w-1)) - w//2

# Column orthogonality gives |chi_i(lambda)| <= floor(sqrt(centralizer)).
# Hence | -chi_A/da + 2 chi_B/db | <= h*(db+2*da)/(da*db).
# Test this against BOTH exact margins; use exact MN if insufficient.
den = da*db
num = db+2*da
summary = Counter()
exact_by_support = Counter()
small = {}
path = []
stats = [0]*5   # sum Z, sum base, mu against trivial, mu squared norm, bad
examples = []

def visit(f,top,run,cent,q):
    C = F[f]*cent
    Z = G//C
    v = hookchar(q,f)
    base,r = divmod(Z*(dm-v),K*dm)
    assert r==0 and 0<=base<=Z, (tuple(path),v,base,r)
    stats[0] += Z
    stats[1] += base
    stats[2] += Z*v
    stats[3] += Z*v*v
    h = isqrt(C)
    if h*num*Z <= min(base,Z-base)*den:
        summary["bounded_by_orthogonality"] += 1
    else:
        summary["direct_MN"] += 1
        exact_by_support[64-f] += 1
        c = tuple(path)
        assert v==mn(M,c)
        a,ra = divmod(Z*mn(X,c),da)
        b,rb = divmod(Z*mn(Y,c),db)
        assert ra==rb==0
        z = base-a+2*b
        if not 0<=z<=Z:
            stats[4] += 1
            if len(examples)<10:
                examples.append((c,Z,base,a,b,z))
        if 64-f<=6:
            small[c] = (Z,base,a,b,z)
    for k in range(min(f,top),1,-1):
        m = run+1 if k==top else 1
        q2 = q
        if k<=32:
            term = q << (bits*k)
            q2 = (q+term if k&1 else q-term) & keep
        path.append(k)
        visit(f-k,k,m,cent*k*m,q2)
        path.pop()

visit(64,65,0,1,1)
assert sum(summary.values())==1741630
assert stats[:4]==[G,G//K,0,G],stats
for c,want in [((),1),((3,),0),((2,2),0)]:
    assert small[c][-1]==want
print("class bounds:",dict(summary),"direct by support:",sorted(exact_by_support.items()))
print("violations:",stats[4],examples)
print("totals: sum Z=64!, sum base=64!/2016, sum Z*chi_mu=0, sum Z*chi_mu^2=64!")
print("type: (size, base, omega_A, omega_B, corrected)")
for c,t in sorted(small.items(),key=lambda i:(sum(i[0]),i[0])):
    print(c,t)
```
