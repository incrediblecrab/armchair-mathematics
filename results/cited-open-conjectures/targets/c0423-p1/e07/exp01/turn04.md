```python
from fractions import Fraction
from functools import reduce
from itertools import product
from math import gcd, isqrt
from sympy import Matrix, factorint, kronecker_symbol

# Determine the odd modular-symbol functional of the Sturm-certified form.
N = 50
units = [u for u in range(N) if gcd(u, N) == 1]
pairs = [(c,d) for c,d in product(range(N), repeat=2) if gcd(c,d,N) == 1]
canon = {(c,d): min((u*c % N, u*d % N) for u in units) for c,d in pairs}
reps = sorted(set(canon.values()))
ix = {v:i for i,v in enumerate(reps)}
idx = {v:ix[w] for v,w in canon.items()}
assert len(reps) == 90

def edge_indices(n, q):
    # Continued-fraction path from infinity to n/q. Each edge represents
    # {g(0),g(infinity)}, indexed by the bottom row of g in SL_2(Z).
    if q < 0:
        n, q = -n, -q
    prev, cur, sign = 1, 0, -1
    while q:
        k, rem = divmod(n,q)
        nxt = k*cur + prev
        yield idx[sign*nxt % N, cur % N]
        prev, cur, sign = cur, nxt, -sign
        n, q = q, rem

rows = []
def relation(terms):
    row = [0]*len(reps)
    for i, v in terms:
        row[i] += v
    rows.append(row)

for i,(c,d) in enumerate(reps):
    at = lambda c,d: idx[c % N, d % N]
    relation([(i,1),(at(d,-c),1)])
    relation([(i,1),(at(d,-c-d),1),(at(-c-d,c),1)])
    relation([(i,1),(at(-c,d),1)])  # odd under r -> -r

    if c == 0:
        assert d == 1
        a,b = 1,0
    else:
        while gcd(c,d) != 1:
            d += N
        a = pow(d,-1,c)
        b = (a*d-1)//c
    assert a*d-b*c == 1

    # T_3 h = -h. Its four maps on endpoints are 3r and (r+j)/3.
    terms = [(i,1)]
    for num, den, sgn in [(a,c,1),(b,d,-1)]:
        for x,y in [(3*num,den)]+[(num+j*den,3*den) for j in range(3)]:
            terms.extend((e,sgn) for e in edge_indices(x,y))
    relation(terms)

ker = Matrix(rows).to_DM().nullspace().to_Matrix()
print("odd Manin system (S,R,reflection,T3+1):",len(rows),"by",len(reps),
      "nullity",ker.rows,flush=True)
assert ker.shape == (1,90)
h = list(map(int,ker.row(0)))
common = reduce(gcd,h)
h = [v//common for v in h]
assert all(sum(a*b for a,b in zip(row,h)) == 0 for row in rows)

def twist_symbol(t):
    # Birch's Gauss sum: Z_t = sum chi_D(a) h({infinity,a/|D|})
    # is proportional to sqrt(|D|) L(E tensor chi_D,1), with the SAME
    # period for all these negative fundamental D.
    m = t//2
    D = -4*t
    ps = list(factorint(m))
    assert t == 2*m and m % 2 == 1 and all(m%(p*p) != 0 for p in ps)
    ch8 = [int(kronecker_symbol(-8 if m%4 == 1 else 8,a)) for a in range(8)]
    chars = []
    for p in ps:
        values = [-1]*p
        for a in range(1,p):
            values[a*a % p] = 1
        values[0] = 0
        chars.append((p,values))
    total = 0
    # Both the character and the functional are odd, so pair a and |D|-a.
    for a in range(1,abs(D)//2,2):
        chi = ch8[a%8]
        for p,values in chars:
            chi *= values[a%p]
        if chi:
            total += chi*sum(h[e] for e in edge_indices(a,abs(D)))
    return 2*total

if twist_symbol(2) < 0:
    h = [-v for v in h]
seedZ = [twist_symbol(t) for t in (2,22,42,62)]
assert seedZ[0] > 0
scale = Fraction(4,seedZ[0])
assert [scale*z for z in seedZ] == [4,36,64,16]
print("primitive odd symbol, nonzero (canonical bottom row,value):",
      [(v,k) for v,k in zip(reps,h) if k])
print("exact Z_2,Z_22,Z_42,Z_62:",seedZ,"; d(t)^2 / Z_t =",scale,flush=True)

def class_number(t):
    count = 0
    for A in range(1,isqrt(4*t//3)+1):
        for b in range(A//2+1):
            C,r = divmod(t+b*b,A)
            if r == 0 and A <= C:
                count += 1 if b == 0 or 2*b == A or A == C else 2
    return count

def two_squares(k):
    v = 4
    for p,e in factorint(k).items():
        if p%4 == 3 and e%2:
            return 0
        if p%4 == 1:
            v *= e+1
    return v

tested = 0
hits = []
for n in list(range(51))+[589,1792]:
    t = 20*n+2
    if any(e>1 for e in factorint(t).values()):
        continue
    z = twist_symbol(t)
    H = class_number(t)
    rf = sum((1 if w==0 else 2)*two_squares(t-25*w*w)
             for w in range(isqrt(t)//5+1))
    d,rem = divmod(5*rf-12*H,4)
    assert rem == 0 and scale*z == d*d
    # Since a norm-2 mod 5 vector has AT MOST one zero coordinate,
    # 3 rf <= r3, so d <= 2H. Thus d^2=9H^2 implies d=-3H, not +3H.
    assert -3*H <= d <= 2*H
    if scale*z == 9*H*H:
        cert = []
        for w in range(isqrt(t)//5+1):
            fac = factorint(t-25*w*w)
            p,e = next((p,e) for p,e in fac.items() if p%4 == 3 and e%2)
            cert.append((w,p,e))
        hits.append((n,t,cert))
    if n in (589,1792):
        print("n,t,Z_t,h,d,rf, d^2/(9h^2):",n,t,z,H,d,rf,
              Fraction(d*d,9*H*H))
    tested += 1
print("independent central-symbol / class-number comparisons:",tested,
      "; equalities (n,t,all slice blockers):",hits)
```
