```python
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, lcm
from sympy import divisors, factorint, primitive_root, totient

def phi(d):
    return int(totient(d))

def sieve(table, hc):
    return sum(sum(sorted(v)[:max(0, len(v)-hc[d])]) for d, v in table.items())

def check(name, table, hsize, hc, verbose=True):
    # Used only for ambient groups with ONE conjugacy class of cyclic
    # subgroups of each occurring order, not necessarily one element class.
    N = sum(map(sum, table.values()))
    assert N % hsize == 0 and set(hc) <= set(table)
    L = sieve(table, hc)
    missed = [(d, sorted(v)) for d, v in sorted(table.items()) if not hc[d]]
    D = sum(sum(v) for _, v in missed)
    assert L <= D
    if verbose or 325*D <= 89*N:
        print(name, "degree", N//hsize, "L", L, "D", D, "delta", Fraction(D,N),
              "missed orders", [d for d,_ in missed], "325D-89|G|", 325*D-89*N)
    if 325*D < 89*N:
        print("STRICT HIT ordinary class sizes at each missed order:", missed)
    return Fraction(D,N)

def perm_order(x):
    seen = set()
    d = 1
    for i in range(len(x)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = x[j], k+1
            d = lcm(d,k)
    return d

def ordinary_counts(gens, expected):
    n = len(gens[0])
    pad = bytes(256-n)
    def mul(p,q):
        return q.translate(p+pad)
    def inv(p):
        q = bytearray(n)
        for i,j in enumerate(p):
            q[j] = i
        return bytes(q)
    I = bytes(range(n))
    todo, unseen = [I], {I}
    for x in todo:
        for a in gens:
            y = mul(a,x)
            if y not in unseen:
                unseen.add(y)
                todo.append(y)
    assert len(unseen) == expected
    conjugators = [(a,inv(a)) for a in gens]
    hc = Counter()
    while unseen:
        x = unseen.pop()
        hc[perm_order(x)] += 1
        todo = [x]
        for x in todo:
            for a,b in conjugators:
                y = mul(a,mul(x,b))
                if y in unseen:
                    unseen.remove(y)
                    todo.append(y)
    return hc

def direct(a,b):
    out = Counter()
    for i,v in a.items():
        for j,w in b.items():
            out[lcm(i,j)] += v*w
    return out

def affine(p,k):
    a = pow(int(primitive_root(p)), (p-1)//k, p)
    return ordinary_counts([bytes((x+1)%p for x in range(p)),
                            bytes(a*x%p for x in range(p))], p*k)

def cyc(n,*cycles):
    p = bytearray(range(n))
    for c in cycles:
        for a,b in zip(c,c[1:]+c[:1]):
            p[a] = b
    return bytes(p)

a4 = ordinary_counts([cyc(4,(0,1,2)),cyc(4,(0,1,3))],12)
a5 = ordinary_counts([cyc(5,(0,1,2,3,4)),cyc(5,(0,1,2))],60)
d6, d10 = affine(3,2), affine(5,2)
j2 = {1:[1],2:[315,2520],3:[560,16800],4:[6300],5:[2016]*2+[12096]*2,
      6:[25200,50400],7:[86400],8:[75600],10:[30240]*2+[60480]*2,
      12:[50400],15:[40320]*2}
assert sum(map(sum,j2.values())) == 604800
for desc,ct in [("A4 x A5",direct(a4,a5)),("A5",a5)]:
    L = sieve(j2,ct)
    print("J2 /",desc,"class-count lower",Fraction(L,604800),
          "325L-89|G|",325*L-89*604800)
# In 5^2:D12, projection modulo the odd kernel preserves the 2-part of
# element order, and the dihedral quotient of order 12 has no element of order 4.
L = sum(sum(v) for d,v in j2.items() if 300%d or d%4==0)
print("J2 / 5^2:D12","lower",Fraction(L,604800),"325L-89|G|",325*L-89*604800)

# J1: standard ATLAS local data. Odd Sylow subgroups are of prime order.
# N(3)=N(5)=N(15)=S3 x D10 up to conjugacy, with a unique cyclic C15
# over its C5. The 6- and 10-subgroups containing a fixed involution
# correspond to the 3- and 5-subgroups of the A5 in C(2)=2 x A5.
# Thus there is one cyclic-subgroup class per listed order. An ordinary
# class of generators has centralizer |N(C_d)| / |N(C_d):C(C_d)|.
N = 175560
local = [(1,N,1),(2,120,1),(3,60,2),(5,60,2),(6,12,2),
         (7,42,6),(10,20,2),(11,110,10),(15,60,4),(19,114,6)]
j1 = {}
for d,normal,aut in local:
    assert normal%aut == phi(d)%aut == 0
    j1[d] = [N//(normal//aut)]*(phi(d)//aut)
assert sum(map(sum,j1.values())) == N
print("J1 ordinary classes by order:",sorted(j1.items()))

def times8(a,b):
    y = 0
    while b:
        if b&1:
            y ^= a
        a <<= 1
        if a&8:
            a ^= 0b1011
        b >>= 1
    return y
semilin = ordinary_counts([bytes(i^1 for i in range(8)),
                           bytes(times8(i,2) for i in range(8)),
                           bytes(times8(i,i) for i in range(8))],168)
psl11 = ordinary_counts([bytes([(i+1)%11 for i in range(11)]+[11]),
                         bytes([11]+[(-pow(i,-1,11))%11 for i in range(1,11)]+[0])],660)
j1_cases = [("PSL2(11)",660,psl11),("2^3:7:3",168,semilin),
            ("2 x A5",120,direct(Counter({1:1,2:1}),a5)),
            ("19:6",114,affine(19,6)),("11:10",110,affine(11,10)),
            ("D6 x D10",60,direct(d6,d10)),("7:6",42,affine(7,6))]
j1_results = [(check("J1 / "+s,j1,h,ct),s) for s,h,ct in j1_cases]
print("J1 minimum over the seven maximal types:",min(j1_results))

# Suzuki group Sz(q): the distinct conjugates of the three cyclic tori
# partition the nonidentity odd-order elements. Their normalizer quotients
# of sizes 2,4,4 act freely on nonidentity torus elements. The involutions
# form one class; the two order-4 classes are inverse to each other.
# Thus meeting an order is sufficient, for these groups too, to meet ALL
# its ordinary classes. This is not assumed for J2 above.
def torus_counts(t,a):
    c = Counter()
    for d in divisors(t):
        if d>1:
            assert phi(d)%a == 0
            c[int(d)] = phi(d)//a
    return c

def suzuki(q):
    r = isqrt(2*q)
    assert r*r==2*q
    N = q*q*(q*q+1)*(q-1)
    tab = {1:[1],2:[N//(q*q)],4:[N//(2*q)]*2}
    for t,a in [(q-1,2),(q-r+1,4),(q+r+1,4)]:
        for d,c in torus_counts(t,a).items():
            assert d not in tab
            tab[d] = [N//t]*c
    assert sum(map(sum,tab.values()))==N
    return N,tab

for e in (3,5,7,9,11,13,15,21,25,27,33,45):
    q = 2**e
    N,tab = suzuki(q)
    r = isqrt(2*q)
    cases = [("point stabilizer",q*q*(q-1),
              Counter({1:1,2:1,4:2})+torus_counts(q-1,1))]
    for t,a in ((q-1,2),(q-r+1,4),(q+r+1,4)):
        ct = Counter({1:1,2:1})+torus_counts(t,a)
        if a==4:
            ct[4]=2
        cases.append((f"N(C{t})",a*t,ct))
    for p in factorint(e):
        q0 = 2**(e//p)
        h,small = suzuki(q0)
        cases.append((f"subfield Sz({q0})",h,Counter({d:len(v) for d,v in small.items()})))
        assert gcd(q-1,h)==q0-1
        assert Fraction(q-q0,2*(q-1)) >= Fraction(3,7)
    ans = [(check(f"Sz({q}) / {s}",tab,h,ct,e<=5),s) for s,h,ct in cases]
    print("Sz(2^%d)"%e,"tested stabilizers",len(ans),"minimum",min(ans))
    assert min(ans)[0] >= Fraction(3,7)

# Uniform lower bounds from missed classes, without extrapolating the sweep:
# point/split-normalizer: both nonsplit tori; nonsplit-normalizer: split torus;
# subfield: split torus elements whose orders do not divide q0-1.
# Certify each lower bound minus 3/7 symbolically for q>=8, q>=q0^3.
from sympy import symbols, expand
x,y = symbols("q q0")
assert expand(7*x*(x-1)-6*(x*x+1)-((x-8)*(x+1)+2))==0
assert expand(7*(x-2)-6*(x-1)-(x-8))==0
assert expand(7*(x-y)-6*(x-1)-((x-y**3)+(y-1)*(y-2)*(y+3)))==0
print("Uniform Suzuki lower bound 3/7 exceeds 89/325 by",Fraction(3,7)-Fraction(89,325))
```
