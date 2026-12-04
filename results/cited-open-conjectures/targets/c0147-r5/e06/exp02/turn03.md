```python
from itertools import permutations
from sympy import QQ, factor
from sympy.polys.rings import ring

# Recover an explicit telescoper for D1, normalized to vanish at the
# lower endpoint. q and z=q^a are kept algebraically independent.
F = QQ.frac_field("q")
q = F.gens[0]
R, z, x = ring("z,x", F)
def Q(k):
    return R.ground_new(q**k)
def H(j):
    return 1-Q(j)*x*x
def shift(p):
    return R.from_dict({(i,k): v*q**k for (i,k),v in p.items()})
def pole(p,j):
    ans = R.zero
    for (i,k),v in p.items():
        ans += R.term_new((i,k%2),v*q**(-j*(k//2)))
    return ans
def ev(p, upper):
    ans = R.zero
    for (i,k),v in p.items():
        ans += R.term_new((i+k*upper,0),v*q**k)
    return ans

S, res, raw = R.zero, {}, {}
for c in (0,1,4):
    j,l = 5-c,7-c
    common = ((x-z*Q(c))*(x-z*Q(1))*(1-Q(6-c)*x)*(1-x)
              *(1-z*Q(6)*x)*(1-z*Q(l)*x))
    N = R.zero
    for b in permutations((0,1,4)):
        if b[2] == c:
            sign = (-1)**sum(b[i]>b[t] for i in range(3) for t in range(i+1,3))
            w = sum((Q(5-i-b[i]) for i in range(3)),R.zero)
            N += sign*w*(1-Q(b[1])*x)*(1-Q(b[0]+1)*x)*common
    raw[c] = N
    u = pole(N,j)*R.ground_new(q**j/(1-q**(l-j)))
    v = pole(N,l)*R.ground_new(q**l/(1-q**(j-l)))
    res[j] = res.get(j,R.zero)+u
    res[l] = res.get(l,R.zero)+v
    S += (N-x*x*(u*H(l)+v*H(j))).exquo(H(j)*H(l))

T = {}
for chain in ((1,3,5,7),(4,6)):
    prev = R.zero
    for j in chain:
        prev = shift(prev)-res[j]
        if prev:
            T[j] = prev
    assert not prev
assert all(k != 2 for i,k in S)
U = R.from_dict({(i,k):v/(q**(k-2)-1) for (i,k),v in S.items()})
den = R.one
for j in T:
    den *= H(j)
bot = x*x*den
top = U*den + sum((x*x*t*den.exquo(H(j)) for j,t in T.items()),R.zero)
top -= bot*ev(top,0)*R.ground_new(1/ev(bot,0)[(0,0)])
assert not ev(top,0) and not ev(top,1)

# Direct cleared identity: B(qx)-B(x) equals the original six terms.
ds = shift(den)
lhs = shift(top)*den*Q(-2)-top*ds
rhs = sum((N*(den*ds).exquo(H(5-c)*H(7-c)) for c,N in raw.items()),R.zero)
assert lhs == rhs
print("Direct symbolic identity and both endpoint zeros verified.",flush=True)
unit, facs = top.factor_list()
print("Telescoper denominator: x^2 times H(j) for",sorted(T))
print("Numerator unit:",factor(R.ground_new(unit).as_expr()),flush=True)
for f,e in facs:
    print("multiplicity",e,":",factor(f.as_expr()),flush=True)
```
