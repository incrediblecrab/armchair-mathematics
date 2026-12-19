```python
from fractions import Fraction as F
from math import gcd, lcm
from functools import lru_cache

G = 4157776806543360000
mass = {d:F(s) for d,s in {
    1:"1/4157776806543360000",2:"39239/12752938598400",3:"341/176359680",
    4:"1061/11612160",5:"17/180000",6:"59/20736",7:"1/1176",8:"79/23040",
    9:"1/243",10:"9/800",11:"1/66",12:"17/324",13:"1/156",14:"1/42",
    15:"271/5400",16:"1/32",18:"1/27",20:"3/40",21:"17/252",22:"1/22",
    23:"2/23",24:"5/72",26:"1/52",28:"1/14",30:"13/120",33:"1/33",
    35:"1/35",36:"1/36",39:"2/39",40:"1/40",42:"1/84",60:"1/60"}.items()}
assert all((m*G).denominator==1 for m in mass.values())

def report(label,miss):
    ds=sorted(set(miss)&mass.keys())
    b=sum((mass[d] for d in ds),F())
    D=b*G
    print(label,"orders certainly missed",ds,"delta >=",b,"D >=",D,
          "margin >=",325*D-89*G,"EXCLUDED" if 325*b>=89 else "UNRESOLVED")

def divs(n):
    return [d for d in range(1,n+1) if n%d==0]
def extension(S,k):
    return {d*t for d in S for t in divs(k)}
def direct(A,B):
    return {lcm(a,b) for a in A for b in B}
def parts(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for p in parts(n-i,i):
            yield (i,)+p
def sym(n,even=False):
    return {lcm(*p) for p in parts(n) if not even or (n-len(p))%2==0}

# Necessary spectrum for the matrix part of Sp, O or U in
# characteristic p. For a queried order d, enumerate possible
# Frobenius orbits of eigenvalues and largest Jordan block lengths.
# Extra symplectic/orthogonal parity restrictions are deliberately dropped.
@lru_cache(None)
def matrix_possible(d,dim,p,q,kind):
    odd=d
    while odd%p==0:
        odd//=p
    pp=d//odd
    @lru_cache(None)
    def orbit(e):
        if e==1:
            return 1,True
        t=(-q if kind=="U" else q)%e
        x=t
        seen={1}
        while x not in seen:
            seen.add(x)
            x=x*t%e
        assert x==1
        return len(seen),(-1)%e in seen
    choices=[]
    for e in divs(odd):
        period,dual=orbit(e)
        if kind=="Sp" and not dual:
            period*=2
        for b in range(1,dim//period+1):
            u=1
            while u<b:
                u*=p
            if pp%u==0:
                choices.append((period*b,e*u))
    # Reusing a type with insufficiently many distinct irreducibles
    # only relaxes the constraints; a negative answer is certified.
    states=[set() for _ in range(dim+1)]
    states[0].add(1)
    for k in range(dim+1):
        for cost,e in choices:
            if k+cost<=dim:
                states[k+cost].update(lcm(a,e) for a in states[k])
    return d in states[-1]

# Factoring out a scalar subgroup can only divide an element's order.
# If a projective element has order d, its preimage contains an element
# of order d (possibly not mapping to a generator). Hence this upper
# spectrum also works for central quotients when only orders matter.
query=set(t for d in mass for t in divs(d))
def envelope(dim,p,q,kind):
    return {d for d in query if matrix_possible(d,dim,p,q,kind)}
def test(label,h,spec):
    assert G%h==0
    report(label,[d for d in mass if h%d or d not in spec])

test("U6(2):S3 <= PGU6(2):2",9196830720*6,extension(envelope(6,2,2,"U"),2))
# No order 35 in Sp8(2): a self-dual 7-part costs 6 dimensions
# and a 5-part costs 4, or a primitive 35-block costs at least 12.
assert not matrix_possible(35,8,2,2,"Sp")
report("Any H with 11,13,23 not dividing |H| and no element of order 35",
       [d for d in mass if any(d%p==0 for p in (11,13,23)) or d%35==0])
test("2^(1+8).O8+(2): odd order injects into O8+(2) <= Sp8(2)",
     512*348364800,{d for d in query if matrix_possible(d//(d&-d),8,2,2,"Sp")})
test("2-group extension of A8 x S3, example order 2^14*|A8|*6",
     2**14*20160*6,{d for d in query if d//(d&-d) in direct(sym(8,True),sym(3))})
test("A9 x S3 (also allow Aut(A9) x S3)",181440*6,direct(sym(9),sym(3)))
j2={1,2,3,4,5,6,7,8,10,12,15}
test("(A5 x J2):2",60*604800*2,extension(direct(sym(5,True),j2),2))
test("(A6 x U3(3)).2",360*6048*2,
     extension(direct(sym(6,True),envelope(3,3,3,"U")),2))
test("(A7 x L2(7)):2",2520*168*2,extension(direct(sym(7,True),{1,2,3,4,7}),2))
test("3^2.U4(3).D8",9*3265920*8,
     extension(extension(envelope(4,3,3,"U"),9),8))

# The matrix part of G2(4) embeds in Sp6(4). For its field coset,
# writing h=A*F, h^2=A*F(A) is similar to its Frobenius twist by A.
# Thus its elementary divisors descend to F2 and are reciprocal.
# Consequently ord(h)/2 passes the relaxed Sp6(2) test.
sp4=envelope(6,2,4,"Sp")
sp2=envelope(6,2,2,"Sp")
g2aut=sp4|{2*a for a in sp2}
test("(A4 x G2(4)):2 <= S4 x Aut(G2(4))",12*251596800*2,
     direct(sym(4),g2aut))

# Other maximal types of J2: embed the odd-part restrictions or the
# exact small simple spectra in the same sieve, with no possible fusion
# mistaken for an actual class hit.
J=604800
jr=[(1,J,1),(2,240,1),(2,1920,1),(3,36,1),(3,1080,1),(4,96,1),
    (5,50,2),(5,300,2),(6,12,1),(6,24,1),(7,7,1),(8,8,1),
    (10,10,2),(10,20,2),(12,12,1),(15,15,2)]
assert sum(J//c*s for d,c,s in jr)==J
for name,h,spec in [
    ("U3(3)",6048,envelope(3,3,3,"U")),
    ("3.A6.2",2160,extension(extension(sym(6,True),3),2)),
    ("A4 x A5",720,direct(sym(4,True),sym(5,True))),
    ("A5 x D10",600,direct(sym(5,True),{1,2,5})),
    ("L3(2):2",336,extension({1,2,3,4,7},2)),
    ("A5",60,sym(5,True)),
    ("2^(2+4):(3 x S3)",1152,{d for d in j2 if d//(d&-d) in {1,3}})]:
    miss=sorted({d for d,c,s in jr if h%d or d not in spec})
    D=sum(J//c*s for d,c,s in jr if d in miss)
    print("J2 /",name,"orders missed",miss,"D >=",D,"delta >=",F(D,J),
          "EXCLUDED" if 325*D>=89*J else "use embedding-specific fusion")
```
