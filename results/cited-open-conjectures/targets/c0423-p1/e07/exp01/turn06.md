```python
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd, isqrt
from sympy import Matrix

# Seek an explicit unconditional sufficient bound using only h(-4t) and t.
# Bound the absolute-value Mellin series via the Petersson norm of 50b1.
N = 50
units = [u for u in range(N) if gcd(u, N) == 1]
canon = {(c,d): min((u*c % N,u*d % N) for u in units)
         for c,d in product(range(N), repeat=2) if gcd(c,d,N) == 1}
reps = sorted(set(canon.values()))
ix = {v:i for i,v in enumerate(reps)}
def at(c,d):
    return ix[canon[c % N,d % N]]

def path(n,q):
    if q < 0:
        n,q = -n,-q
    prev,cur,sign = 1,0,-1
    while q:
        k,rem = divmod(n,q)
        nxt = k*cur+prev
        yield at(sign*nxt,cur)
        prev,cur,sign = cur,nxt,-sign
        n,q = q,rem

rows = []
def rel(terms):
    row = [0]*len(reps)
    for i,k in terms:
        row[i] += k
    return row

for i,(c,d) in enumerate(reps):
    rows += [rel([(i,1),(at(d,-c),1)]),
             rel([(i,1),(at(d,-c-d),1),(at(-c-d,c),1)])]
    if c == 0:
        a,b = 1,0
    else:
        while gcd(c,d) != 1:
            d += N
        a = pow(d,-1,c)
        b = (a*d-1)//c
    assert a*d-b*c == 1
    terms = [(i,1)]
    for num,den,sign in [(a,c,1),(b,d,-1)]:
        for x,y in [(3*num,den)]+[(num+j*den,3*den) for j in range(3)]:
            terms.extend((e,sign) for e in path(x,y))
    rows.append(rel(terms))

def eigenline(sign):
    mat = rows+[rel([(i,1),(at(-c,d),-sign)]) for i,(c,d) in enumerate(reps)]
    ker = Matrix(mat).to_DM().nullspace().to_Matrix()
    assert ker.shape == (1,90)
    h = list(map(int,ker.row(0)))
    k = reduce(gcd,h)
    h = [x//k for x in h]
    assert all(sum(x*y for x,y in zip(row,h)) == 0 for row in mat)
    return h

plus,minus = eigenline(1),eigenline(-1)
e0 = abs(sum(plus[e] for e in path(0,1)))
z2 = abs(sum(chi*sum(minus[e] for e in path(a,8))
             for a,chi in [(1,1),(3,1),(5,-1),(7,-1)]))
assert e0 > 0 and z2 == 4

# Area in primitive (plus,minus) coordinates. Each Farey triangle occurs
# three times. The area is half an edge determinant. Replacing the image
# of each edge under 2*pi*i*integral(f dz) by its chord preserves total
# area: opposite edges' corrections cancel, being translates in C.
area = abs(Q(sum(plus[i]*minus[at(d,-c-d)]-minus[i]*plus[at(d,-c-d)]
                 for i,(c,d) in enumerate(reps)),6))
assert area > 0
print("primitive Farey area, |plus(infty->0)|, |odd twist sum at -8|:",
      area,e0,z2)

# If A,B are the absolute scales of the two symbol coordinates, then
# 4*pi^2*||f||^2 = area*A*B, with the unnormalized Petersson integral.
# A=|L(E,1)|/e0; B=sqrt(8)*L(E_{-8},1)/4, hence B*K=2 exactly,
# where d(t)^2=K*sqrt(t)*L(E_{-4t},1) (four seeds calibrated in turn 4).
pi_lo,pi_hi = Q(333,106),Q(355,113)
def exp_partial(x,n):
    term = total = Q(1)
    for k in range(1,n+1):
        term *= -x/k
        total += term
    return total

scale = 10**12
r = isqrt(50*scale**2)
qlo = exp_partial(2*pi_hi*scale/r,19)
qhi = exp_partial(2*pi_lo*scale/(r+1),20)
assert 0 < qlo < qhi < 1
a = [1,1,-1,1,0,-1,-2,1,-2,0,-3,-1,4,-2,0]
lo = sum(Q(x,n)*(qlo if x>=0 else qhi)**n for n,x in enumerate(a,1))
hi = sum(Q(x,n)*(qhi if x>=0 else qlo)**n for n,x in enumerate(a,1))
tail = 2*qhi**16/(1-qhi)  # |a(n)|/n <= 2
Lupper = 2*max(abs(lo-tail),abs(hi+tail))
def up(x,den=10**8):
    return Q(-((-x.numerator*den)//x.denominator),den)
Lupper = up(Lupper)
Kupper = Q(2239464418345574,10**15)
print("rigorous upper bound on |L(E,1)|:", Lupper)

# For M(s)=sum |a(n)|^2 exp(-sn)/n, Fourier orthogonality integrates
# |f|^2 on the strip y>=s/(4*pi), giving M(s)/(4*pi). Distinct primitive
# bottom rows of Gamma_0(50), up to sign, have determinant divisible by
# 50. At fixed z their vectors (cz+d)/sqrt(Im z) have lengths <=1/sqrt(y)
# in this strip, so distinct projective angles are separated by >=50*y
# radians. The strip multiplicity is <=max(1,pi/(50*y)).
# Consequently s*M(s) <= 4*pi*||f||^2*exp(s0-1), s0=4*pi^2/50<1:
# use the strip bound below s0, and M(s)<=exp(s0-s)*M(s0) above s0.
s0hi = 4*pi_hi**2/N
assert s0hi < 1
decay = up(exp_partial(1-s0hi,10))

# Only odd n enter the quadratic twist. Cauchy-Schwarz on
# |a(n)| n^{-3/4} times n^{-1/4}, with exp(-xn) split equally,
# gives |L_twist|^2 <= 20*C*t for x=pi/(10t), C=sup_s s*M(s).
# Indeed Laplace integrating M(s)<=C/s and sum_odd exp(-sn)<=1/(2s)
# against u^{-1/2}/sqrt(pi) at s=x+u gives the two squared norms
# <=C*sqrt(pi/x) and sqrt(pi/x)/2. The Mellin root factor is at most 2.
# Thus d^4/t^2 <= 20*K^2*C <= (40/pi)*area*(Lupper/e0)*Kupper*decay.
D4 = up(40*area*Lupper*Kupper*decay/(e0*pi_lo))
R = up(D4/81)
print("uniform d(t)^4/t^2 upper bound:",D4)
print("squarefree miss requires h(-4t)^4/t^2 <=",R)
k = isqrt(isqrt((R.numerator*10**12)//R.denominator))+1
assert Q(k,1000)**4 > R
print("unconditional sufficient condition: 1000*h(-4t) >=", k, "* sqrt(t)")
```
