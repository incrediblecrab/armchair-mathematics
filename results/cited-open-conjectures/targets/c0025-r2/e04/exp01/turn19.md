```python
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd, lcm

# Combine only masses certified in previous runs. An unlisted class
# contributes zero to a lower bound, never to an assertion of a hit.
co1 = 4157776806543360000
cm = {d:F(s) for d,s in {
    1:"1/4157776806543360000",2:"39239/12752938598400",3:"341/176359680",
    4:"1061/11612160",5:"17/180000",6:"59/20736",7:"1/1176",8:"79/23040",
    9:"1/243",10:"9/800",11:"1/66",12:"17/324",13:"1/156",14:"1/42",
    15:"271/5400",16:"1/32",18:"1/27",20:"3/40",21:"17/252",22:"1/22",
    23:"2/23",24:"5/72",26:"1/52",28:"1/14",30:"13/120",33:"1/33",
    35:"1/35",36:"1/36",39:"2/39",40:"1/40",42:"1/84",60:"1/60"}.items()}
suz = 448345497600
sr = [(24,24,1,0),(21,21,2,1),(20,20,1,0),(18,18,2,0),
      (15,45,2,3),(15,15,1,2),(14,28,1,0),(13,13,2,1),
      (12,288,1,6),(12,48,1,2),(12,24,1,0),(12,36,1,0),(12,72,1,0),
      (11,11,1,0),(10,40,1,4),(10,20,1,2),(9,54,2,0),
      (8,192,1,6),(8,32,1,0),(8,64,1,2),(7,84,1,4)]
sm = Counter()
for d,c,s,f in sr:
    sm[d] += F(s,c)
assert sum(sm.values()) == F(420869,432432)
assert 1-sum(cm.values()) == F(4817171477,183891708000)

def cert(label,N,m,orders):
    ds=sorted(set(orders)&m.keys())
    b=sum((m[d] for d in ds),F())
    D=N*b
    assert D.denominator==1 and all((N*m[d]).denominator==1 for d in ds)
    print(label, "missed",ds,"D >=",int(D),"delta >=",b,
          "325D-89|G| >=",int(325*D-89*N),
          "EXCLUDED" if 325*b>=89 else "UNRESOLVED")
    return b
def test(label,N,m,h,absent=(),upper=None):
    assert N%h==0,(label,h)
    return cert(label,N,m,[d for d in m if h%d or any(d%a==0 for a in absent)
                           or (upper is not None and d not in upper)])
def parts(n,k=1):
    if n==0:
        yield ()
    for i in range(k,n+1):
        for p in parts(n-i,i):
            yield (i,)+p
def sym(n,even=False):
    return {lcm(*p) for p in parts(n) if not even or (n-len(p))%2==0}
def direct(S,T):
    return {lcm(s,t) for s,t in product(S,T)}
def extension(S,k):
    return {s*t for s in S for t in range(1,k+1) if k%t==0}

# Delicate Co1 case: prove absences of 9 and 35 inside G2(4) rather
# than making any assumption about a possible class fusion.
g24=4**6*(4**6-1)*(4**2-1)
assert g24==251596800 and g24%27==0 and g24%81!=0
# Long-root SL3(4) acts on split octonions by X on F4^3 and
# inverse-transpose X on its dual. Its determinant-one monomial group
# below consists of diagonal cube roots and a cyclic coordinate shift.
P3={(a,b,(-a-b)%3,k) for a,b,k in product(range(3),repeat=3)}
def mul(x,y):
    a=x[:3]; b=y[:3]; k=x[3]
    return tuple((a[i]+b[(i-k)%3])%3 for i in range(3))+((k+y[3])%3,)
assert len(P3)==27 and {mul(x,y) for x,y in product(P3,repeat=2)}==P3
assert {mul(mul(x,x),x) for x in P3}=={(0,0,0,0)}
# In Sp6(4), eigenvalues of odd order occur in complete orbits under
# Frobenius and inversion. Minimize the dimension needed for order 35.
def orbit_cost(e,q):
    u={1%e}
    while True:
        t=u|{q*x%e for x in u}|{(-x)%e for x in u}
        if t==u:
            return len(t)
        u=t
cost={e:orbit_cost(e,4) for e in (5,7,35)}
must=min(cost[5]+cost[7],cost[35])
assert cost=={5:2,7:6,35:12} and must>6
print("G2(4): Sylow-3 exponent 3; smallest possible symplectic dimension for order 35:",must)
# An element of odd order is inside A4 x G2(4), and A4 supplies
# neither order 9 nor either prime factor of 35.
b=cert("Co1 / (A4 x G2(4)):2",co1,cm,[9,11,18,22,23,33,35,36])
print("Compact certificate: masses",[(d,str(cm[d])) for d in (9,11,18,22,23,33,35,36)],
      "excess above 89/325",b-F(89,325))
assert b>F(89,325)

# Other remaining Co1 orders. For the 2-local examples, the odd order
# of a cyclic group is unchanged by projecting through the 2-kernel.
j2spec={1,2,3,4,5,6,7,8,10,12,15}
mc=898128000
mcr=[(1,mc,1),(2,40320,1),(3,972,1),(3,29160,1),(4,96,1),(5,25,1),
     (5,750,1),(6,36,1),(6,360,1),(7,14,2),(8,8,1),(9,27,2),
     (10,30,1),(11,11,2),(12,12,1),(14,14,2),(15,30,2),(30,30,2)]
assert sum(F(s,c) for d,c,s in mcr)==1
# Exact hits from the McL action in degree 275, whose stabilizer is U4(3).
u43={d for i,(d,c,s) in enumerate(mcr) if i not in (6,12,13,15,16,17)}
assert 10 not in u43 and 35 not in u43
u33={1,2,3,4,6,7,8,12} # only the absence of 9 is needed below
assert 9 not in sym(6,True)
# Every 3-element in PSU3(3) has exponent at most 3:
# a unipotent 3-by-3 matrix has (I+N)^3=I.
checks=[
    ("A9 x S3",181440*6,(),direct(sym(9),sym(3))),
    ("(A5 x J2):2",60*604800*2,(),extension(direct(sym(5,True),j2spec),2)),
    ("(A6 x U3(3)).2",360*6048*2,(9,),None),
    ("(A7 x L2(7)).2",2520*168*2,(),extension(direct(sym(7,True),{1,2,3,4,7}),2)),
    ("3^2.U4(3).D8",9*3265920*8,(35,),None),
    ("2^(2+12).(A8 x S3)",2**14*20160*6,(35,),None),
    ("2^(4+12).(S3 x 3.S6)",2**16*6*3*720,(),None),
    ("(D10 x (A5 x A5).2).2",10*60*60*4,(),None)]
for name,h,absent,upper in checks:
    test("Co1 / "+name,co1,cm,h,absent,upper)

# Resolve all three outstanding Suzuki bounds from run 18. In
# 3.U4(3).2 an order-20 element would have a square of order 10
# in 3.U4(3), hence give order 10 in U4(3), impossible.
for name,h,upper in [
    ("3.U4(3).2",3*3265920*2,extension(extension(u43,3),2)),
    ("J2:2",2*604800,extension(j2spec,2)),
    ("A7",2520,sym(7,True)),
    ("(A4 x L3(4)).2",12*20160*2,
     extension(direct(sym(4,True),{1,2,3,4,5,7}),2))]:
    test("Suz / "+name,suz,sm,h,upper=upper)
print("Suz / 3.U4(3).2 short certificate")
cert("orders 11,13,20",suz,sm,[11,13,20])

# For the Co2 2-local stabilizer left open by the order-only sieve,
# the derived group of its normal 2^4 x 2^(1+6) is characteristic of
# order 2. The stabilizer is therefore in an involution centralizer.
c2=42305421312000
h=16*128*20160
ct=[(743178240,16338309120000),(41287680,16674066432000),(1474560,21257153740800)]
allowed=[(c,D) for c,D in ct if c%h==0]
assert allowed
print("Co2 / (2^4 x 2^(1+6)).A8: |H|",h,"compatible (|C(t)|,D lower bound)",allowed,
      "delta >=",F(min(D for c,D in allowed),c2))

# J2 subgroup spectra, including maximal types not represented by the
# prime-order normalizer computations. Keep a bound and an exact
# coset count separate even if both exclude the same embedding.
J=604800
jr=[(1,J,1),(2,240,1),(2,1920,1),(3,36,1),(3,1080,1),(4,96,1),
    (5,50,2),(5,300,2),(6,12,1),(6,24,1),(7,7,1),(8,8,1),
    (10,10,2),(10,20,2),(12,12,1),(15,15,2)]
jm=Counter()
for d,c,s in jr:
    jm[d]+=F(s,c)
assert sum(jm.values())==1
for name,h,spec in [
    ("A4 x A5",720,direct(sym(4,True),sym(5,True))),
    ("A5 x D10",600,direct(sym(5,True),{1,2,5})),
    ("L3(2):2",336,extension({1,2,3,4,7},2)),
    ("A5",60,sym(5,True)),
    ("2^(2+4):(3 x S3)",1152,{d for d in jm if d//(d&-d) in (1,3)}),
    ("5^2:D12",300,extension({1,2,3,6},5))]:
    test("J2 / "+name,J,jm,h,upper=spec)

print("Exact low sporadic proportions distinguished from sieve lower bounds:")
for name,N,D in [
    ("Co3 / McL:2",495766656000,158406494400),
    ("M22 / A7 (research log)",443520,149940),
    ("M11 / M10",7920,2760),
    ("M23 / M22",10200960,3704448),
    ("Co2 / U6(2):2",42305421312000,19887091259904),
    ("Co1 / Co2",co1,2144998530389826240),
    ("Co1 / Co3",co1,2393330035327851840)]:
    print(name,"D",D,"delta",F(D,N),"325D-89|G|",325*D-89*N)
```
