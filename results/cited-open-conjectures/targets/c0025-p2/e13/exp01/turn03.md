```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from sympy import symbols, expand

# For q=v^r, r>=2, t is coprime to v*(v^2-1). Divisibility
# by |PGL3(v)| or |PGU3(v)| therefore requires t <= v^2+v+1.
X = symbols("X")
v = X + 3
print("3*(lower bound on t - upper bound on subfield factor), v=3+X:",
      expand(v**4-v**2+1-3*(v**2+v+1)))
print("v=2, r>=3: lower bound on t", F(8**2-8+1,3), "vs", 7)
for e in (1,-1):
    q = 4
    t = (q*q+e*q+1)//gcd(3,q-e)
    print("q=4",e,"t",t,"gcd with PGL3(2), PGU3(2):",
          [gcd(t,2**3*(2**3-h)*(2**2-1)) for h in (1,-1)])

# The exceptional almost simple templates have socle A5, A6, A7
# or L2(7); the Hessian normalizers have only primes 2 and 3.
# Of all these orders, only a single factor 7 can contribute to t.
for name,order in [("Aut(A5)",120),("Aut(A6)",1440),("Aut(A7)",5040),
                   ("Aut(L2(7))",336),("3^2:GL2(3)",432)]:
    z = order
    for p in (2,3,5):
        while z % p == 0:
            z //= p
    print(name, "order after removing primes 2,3,5:", z)
for e in (1,-1):
    # t=7 implies q^2-q+1 <= 21, hence q<=5.
    print("t=7 parameters",e, [q for q in range(2,6)
          if (q*q+e*q+1)//gcd(3,q-e)==7])

# Certify that the fixed-seven / all-involutions enumeration covers
# every embedding of A7 or L2(7), not merely some generated copies.
def compose(a,b):
    return tuple(a[i] for i in b)
def size(a,b):
    todo = [tuple(range(7))]
    seen = set(todo)
    for x in todo:
        for y in (compose(a,x),compose(b,x)):
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return len(todo)

a = (1,2,3,4,5,6,0)
for i,j,k,l in combinations(range(7),4):
    b = list(range(7))
    b[i],b[j],b[k],b[l] = j,i,l,k
    if size(a,b)==2520:
        print("A7 generating pair on 0..6:",a,tuple(b))
        break
else:
    raise ArithmeticError("no A7 generating pair found")

# F_8^* represented by 1..7; multiply by z mod z^3+z+1.
def times_z(x):
    return (x<<1) ^ (11 if x&4 else 0)
a = tuple(times_z(x)-1 for x in range(1,8))
for i in range(3):
    for j in range(3):
        if i!=j:
            b = tuple((x^(((x>>j)&1)<<i))-1 for x in range(1,8))
            if size(a,b)==168:
                break
    else:
        continue
    break
assert size(a,b)==168
print("L2(7)=GL3(2) generating pair on 0..6:",a,b)
for h in (168,2520):
    possible = [m for m in (7,21) if h%m==0 and (h//m)%7==1]
    assert possible==[21]
    print("|K|",h,"possible |N_K(C7)|",possible,
          "so N_G(C7)<=K and N_G(K)=K by Sylow conjugacy")

# Compare all the exact small normalizer results to the independent
# complement-class calculation: the two non-toral cosets of C_t in
# its normalizer fuse into one G-class, represented by a 3-cycle.
for e,q,expected in [(1,2,F(3,8)),(1,4,F(193,320)),(-1,3,F(521,864)),
                     (-1,4,F(1001,1600)),(-1,5,F(1373,2000))]:
    d = gcd(3,q-e)
    t = (q*q+e*q+1)//d
    n = q**3*(q**3-e)*(q*q-1)//d
    c = q*q if q%3==0 else (q-e)**2 if d==3 else q*q-1
    val = 1-F(1,n)-F(t-1,3*t)-F(1,c)
    assert val==expected
    print("sign,q",e,q,"|G|,t,centralizer of complement generator",n,t,c,
          "exact delta",val)
print("sharp margin",F(2,7)-F(89,325))
```
