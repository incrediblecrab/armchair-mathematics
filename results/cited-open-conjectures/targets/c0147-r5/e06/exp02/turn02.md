```python
from itertools import permutations
from sympy import QQ
from sympy.polys.rings import ring

# z=q^a and x=q^h, h=a-v. Keep z independent to test all a at once.
F = QQ.frac_field("q")
q = F.gens[0]
R, z, x = ring("z,x", F)
def Q(k):
    return R.ground_new(q**k)
def H(j):
    return 1-Q(j)*x**2
def dilate(p):
    return R.from_dict({(i,k): v*q**k for (i,k),v in p.items()})
def at_pole(p,j):
    ans = R.zero
    for (i,k),v in p.items():
        ans += R.term_new((i,k%2), v*q**(-j*(k//2)))
    return ans
def endpoint(p, upper):
    ans = R.zero
    for (i,k),v in p.items():
        ans += R.term_new((i+(k if upper else 0),0), v*q**k)
    return ans

# Apart from an overall factor independent of h, the D1 summand is
# sum_c N_c / (x^2 H(5-c) H(7-c)). The extra h=a term for c=0
# is zero because of the factor x-z. All other interlacings hold.
res = {}
S = R.zero
for c in (0,1,4):
    j,l = 5-c,7-c
    common = ((x-z*Q(c))*(x-z*Q(1))*(1-Q(6-c)*x)*(1-x)
              *(1-z*Q(6)*x)*(1-z*Q(l)*x))
    N = R.zero
    for b in permutations((0,1,4)):
        if b[2] != c:
            continue
        sign = (-1)**sum(b[i]>b[t] for i in range(3) for t in range(i+1,3))
        w = sum((Q(5-i-b[i]) for i in range(3)), R.zero)
        N += sign*w*(1-Q(b[1])*x)*(1-Q(b[0]+1)*x)*common
    rj = at_pole(N,j)*R.ground_new(q**j/(1-q**(l-j)))
    rl = at_pole(N,l)*R.ground_new(q**l/(1-q**(j-l)))
    res[j] = res.get(j,R.zero)+rj
    res[l] = res.get(l,R.zero)+rl
    S += (N-x**2*(rj*H(l)+rl*H(j))).exquo(H(j)*H(l))

# Construct A with summand A(qx)-A(x) by matching shifted poles.
# A possible drift (x^0 Laurent term) is checked separately.
T = {}
obstructions = []
for chain in ((1,3,5,7),(4,6)):
    prev = R.zero
    for j in chain:
        prev = dilate(prev)-res[j]
        if j != chain[-1] and prev:
            T[j] = prev
    obstructions.append(len(prev))
drift = R.from_dict({(i,k):v for (i,k),v in S.items() if k==2})
print("Unmatched poles in odd/even chains; drift terms:", obstructions, len(drift), flush=True)
if not any(obstructions) and not drift:
    U = R.from_dict({(i,k):v/(q**(k-2)-1) for (i,k),v in S.items()})
    den = R.one
    for j in T:
        den *= H(j)
    top = U*den
    for j,t in T.items():
        top += x**2*t*den.exquo(H(j))
    bot = x**2*den
    lo,hi = endpoint(top,False),endpoint(top,True)
    check = hi*endpoint(bot,False)-lo*endpoint(bot,True)
    print("Antidifference poles:", sorted(T), "numerator terms:", len(top))
    print("Lower and upper endpoint individually zero:", not lo, not hi)
    print("Cleared numerator of A(qz)-A(q):", check, flush=True)
```
