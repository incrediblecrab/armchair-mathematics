```python
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import gcd, lcm, prod

G = 2**36 * prod(2**i - (-1)**i for i in (2,5,6,8,9,12)) // 3
K = 2 * 2**15 * prod(2**i - (-1)**i for i in range(2,7)) // 3
H = 3510*K

# A Sylow 7-subgroup P is cyclic of order 7. In GU6(2) its two
# mutually dual 3-dimensional primary blocks give centralizer 4^3-1.
# Determinant onto: on F_64^* it is the norm to F_4^* raised to
# 1-(-2)=3 if written incorrectly; for a dual pair the determinant
# is d*d^(-2)=d^(-1), hence onto.
assert {4**i % 7 for i in range(3)} == {1,2,4}
assert (-2)%7 not in {1,2,4}
assert H % 7 == 0 and H % 49 != 0
ck = 2*(4**3-1)//3//3
nk, = [ck*d for d in (1,2,3,6)
       if K%(ck*d) == 0 and (K//(ck*d))%7 == 1]
f = 1
for s in (693,2816):
    B = K//s
    if B%7:
        continue
    nb, = [7*d for d in range(1,nk//7+1)
           if nk%(7*d)==0 and B%(7*d)==0 and B//(7*d)%7==1]
    f += nk//nb
assert nk//ck == 6
ch = ck*f
print("7-local (C_K,N_K,fixed transpositions,C_H):",ck,nk,f,ch)
assert ch == 42  # rules out both 28 and 35, but not 21

# Witness order 16 in the ATLAS subgroup 2^10:M22, using the
# twice-shortened extended Golay module. A dual module has the same
# unipotent block sizes, so the order-16 test is unchanged by duality.
def span(b):
    ans = [0]
    for v in b:
        ans += [u^v for u in ans]
    return ans

def coord(w,i):
    return (w>>i)&1

poly = sum(1<<i for i in (0,1,5,6,7,9,11))
basis = [(poly<<i) | (1<<23) for i in range(12)]
code = set(span(basis))
assert len(code)==4096 and {w.bit_count() for w in code}=={0,8,12,16,24}
O = min(w for w in code if w.bit_count()==8)
inside = [i for i in range(24) if coord(O,i)]
outside = [i for i in range(24) if not coord(O,i)]
forms = []
for w in sorted(code):
    if not (w&O) and not coord(w,outside[0]) and w not in span(forms):
        forms.append(w)
assert len(forms)==4
lab = {sum(coord(w,i)<<j for j,w in enumerate(forms)): i for i in outside}
assert len(lab)==16
p = list(range(24))
for x,i in lab.items():
    p[i] = lab[x^((x<<1)&15)^1]

def move(w,p):
    return sum(1<<j for i,j in enumerate(p) if coord(w,i))

outparts = [move(v & ~O,p) for v in basis]
for perm in permutations(inside):
    if all((part | sum(1<<j for i,j in zip(inside,perm) if coord(v,i))) in code
           for v,part in zip(basis,outparts)):
        for i,j in zip(inside,perm):
            p[i]=j
        break
else:
    raise ArithmeticError("octad permutation did not extend")
fixed = [i for i in range(24) if p[i]==i]
assert len(fixed)==2
short = sorted(v for v in code if all(not coord(v,i) for i in fixed))
assert len(short)==1024
def after_eight(v):
    x=0
    for _ in range(8):
        x=v^move(x,p)
    return x
assert all(move(move(move(move(move(move(move(move(1<<i,p),p),p),p),p),p),p),p)==1<<i
           for i in range(24))
v = next(v for v in short if after_eight(v))
print("order 16 witness: 0-based permutation images",p,"fixed",fixed,
      "translation word",hex(v),"eighth power translation",hex(after_eight(v)))

# Witness order 24 in full O8+(2) inside the ATLAS D4(2):S3
# subgroup. Seek a minus-type quadratic form fixed by one 6-block.
J = lambda x: x^(x>>1)
ij = list(combinations(range(6),2))
def cross(mask,x):
    return sum(coord(mask,k)*coord(x,i)*coord(x,j)
               for k,(i,j) in enumerate(ij))%2
def polar(mask,x,y):
    return cross(mask,x)^cross(mask,y)^cross(mask,x^y)
def find_form():
    for m in range(1<<len(ij)):
        if not all(polar(m,J(1<<i),J(1<<j))==coord(m,k)
                   for k,(i,j) in enumerate(ij)):
            continue
        if any(all(not polar(m,x,1<<i) for i in range(6)) for x in range(1,64)):
            continue
        low = sum(polar(m,1<<i,1<<(i+1))<<i for i in range(5))
        for d in (low,low|32):
            vals=[cross(m,x)^((d&x).bit_count()%2) for x in range(64)]
            if vals.count(0)==28 and all(vals[J(x)]==vals[x] for x in range(64)):
                return m,d
    raise ArithmeticError("no minus form")
m,d = find_form()
# The anisotropic plane has one zero; cycling its three nonzeros
# gives the commuting 3-part. The orthogonal sum has plus type.
print("order 24 witness: quadratic cross/diagonal masks",hex(m),hex(d),
      "orthogonal sum zeros",28+3*36)

# All possible simple-parent orders from turn 2's connected centralizer
# types: the largest unipotent orders for E6,D4,A5,A3,A2,A1 at p=2
# are respectively 16,8,8,4,4,2. A central 3-quotient preserves them.
max2 = {1:16,3:8,5:4,7:4,9:2,11:2,13:1,15:2,17:1,19:1,21:1,33:1,35:1}
parent = {odd*2**i for odd,b in max2.items() for i in range(b.bit_length())}
def cycle_orders(n,least=1):
    if n==0:
        yield 1
    for a in range(least,n+1):
        for b in cycle_orders(n-a,a):
            yield lcm(a,b)
# S10 in Fi22; 11,13 by Cauchy; 22 by turn 1; 16,24 above.
# K has order 18: in GU6 use a norm-one order-9 eigenvalue on a
# unitary 3-block, correct its determinant on a 1-block, leave two
# identity coordinates. Project to PSU6 then use K's central involution.
present = set(cycle_orders(10)) | {11,13,16,18,22,24}
absent = sorted(parent-present)
assert absent==[17,19,28,33,35]

# In either 7-centralizer type A2(q), unipotents of order 4 are
# exactly the single 3-blocks. All unipotents number q^6; central
# isogenies in odd degree preserve them and their orders.
def single_block_fraction(q):
    gl = prod(q**3-q**i for i in range(3))
    return Q(gl,q**2*(q-1)*q**6)
mass28 = [j*single_block_fraction(q) for q,j in [(2,Q(8,147)),(4,Q(64,2205))]]
mass = {17:Q(2,17),19:Q(2,19),28:sum(mass28),33:Q(2,33),35:Q(2,35)}
print("order-28 contributions by q=2,4:",mass28)
for o in absent:
    a=mass[o]*G
    assert a.denominator==1
    print("absent order",o,"elements",a,"mass",mass[o])
lb=sum(mass.values())
print("complete absent-order mass",lb,"D_lower",lb*G,"gap",lb-Q(89,325),
      "325*D_lower-89*|G|",(325*lb-89)*G)
```
