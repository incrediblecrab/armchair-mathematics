```python
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd
from sympy import factorint

# Count CRT classes for m=h*p1*...*pk, not only k=1. The pi are
# distinct odd primes outside 2*3*5*7 and the discriminants in use.
# Conditioning their product mod 5 is independent of every sign below.
F = {
    3:(1,1,1),4:(1,0,1),51:(1,1,13),67:(1,1,17),88:(1,0,22),
    123:(1,1,31),132:(1,0,33),163:(1,1,41),187:(1,1,47),
    228:(1,0,57),267:(1,1,67),408:(1,0,102),483:(7,7,19),
    532:(7,0,19),708:(1,0,177),1092:(13,0,21),1428:(19,4,19),
    1848:(3,0,154),1912:(13,8,38),552:(7,6,21),564:(10,6,15),
    852:(7,4,31),984:(1,0,246),1128:(13,4,22),1572:(1,0,393),
    1716:(15,12,31),1992:(1,0,498),203:(3,1,17),259:(5,1,13),
    308:(3,2,26),868:(13,4,17),952:(13,6,19),1288:(17,2,19)
}
sets = {
    1:([4,67,88,163,187],[1912]),
    3:([3,51,123,132,228,267,408,708],[552,564,852,984,1128,1572,1716,1992]),
    7:([187,532],[203,259,308,868,952,1288]),
    21:([3,132,483,1092,1428,1848],[203,308,552,852])
}
fac = {d:factorint(d) for d in F}
assert all(4*a*c-b*b==d and d%5 for d,(a,b,c) in F.items())
qs = sorted({3,7}|{q for ff in fac.values() for q in ff if q>2})
v = {q:1<<(i+2) for i,q in enumerate(qs)}

def bit(x,q):
    assert x%q
    return int(pow(x%q,(q-1)//2,q)!=1)

def code8(r):
    return int(r%4==3) + 2*int(r%8 in (3,5))

def rule(h,d):
    a,b,c = F[d]
    if any(bit(-d,q) for q in (3,7) if h%q==0 and d%q):
        return None
    allowed = {(a*x*x+b*x*y+c*y*y)%8 for x in range(8) for y in range(8)}
    allowed = {code8(t) for t in (1,3,5,7) if (t*h)%8 in allowed}
    eq = []
    for mask in (1,2,3):
        rhs = {(mask&t).bit_count()%2 for t in allowed}
        if len(rhs)==1:
            eq.append((mask,rhs.pop()))
    assert allowed=={t for t in range(4) if all((t&u).bit_count()%2==s for u,s in eq)}
    # Quadratic reciprocity: character bit of (-d/pi).
    split = 1
    for q,k in fac[d].items():
        if q==2:
            if k%2:
                split ^= 2
            continue
        if k%2:
            split ^= v[q]
            if q%4==3:
                split ^= 1
        e = a if a%q else c
        if h%q:
            eq.append((v[q],bit(e*h,q)))
        elif k==1:
            eq.append((v[q],bit(e*(d//q)*(h//q),q)))
        else:
            return None
    return split,eq

def extend(basis,eq):
    out = basis.copy()
    for x,s in eq:
        while x:
            t = x.bit_length()
            if t not in out:
                out[t] = x,s
                break
            u,b = out[t]
            x,s = x^u,s^b
        if not x and s:
            return None
    return out

def polynomial(h,ds):
    fixed = []
    if h%3:
        fixed.append((v[3],1^bit(h,3)))
    if h%7:
        fixed.append((v[7],bit(h,7)))
    baseline = extend({},fixed)
    terms = [z for d in ds if (z:=rule(h,d)) is not None]
    coeff = defaultdict(Fraction)
    def visit(i,product_basis,split_basis,sign):
        for j in range(i,len(terms)):
            mask,eq = terms[j]
            # Conditional on the total character vector, the first k-1
            # prime vectors are freely chosen; the last is determined.
            B = extend(product_basis,[(mask,0)]+eq)
            if B is None:
                continue
            S = extend(split_basis,[(mask,0)])
            coeff[len(S)] += Fraction(sign,1<<(len(B)-len(baseline)))
            visit(j+1,B,S,-sign)
    visit(0,baseline,{},1)
    return {r:c for r,c in sorted(coeff.items()) if c}

def value(poly,k):
    return sum(c*Fraction(1,2**(k-1))**r for r,c in poly.items())

expected = {1:(Fraction(59,64),Fraction(121,128)),
            3:(Fraction(123,128),Fraction(507,512)),
            7:(Fraction(11,32),Fraction(201,256)),
            21:(Fraction(25,32),Fraction(115,128))}
for h,(s,a) in sets.items():
    for idx,ds in enumerate((s,s+a)):
        poly = polynomial(h,ds)
        assert value(poly,1)==expected[h][idx]
        print("h",h,("singleton","all full genera")[idx],
              "coefficients in X=2^(-(k-1)):",
              " ".join(f"{r}:{c}" for r,c in poly.items()))
        print("exact generic CRT-tuple fractions k=1,2,3,4:",
              [str(value(poly,k)) for k in (1,2,3,4)])

# Independent check for k=2 in h=7 singleton branch: enumerate the
# prime residues and Legendre bits individually, including the fixed
# product condition mod 3. Compare actual form rules, no rank counting.
types = list(product((1,3,5,7),product((0,1),repeat=5)))
tested = covered = 0
for r,x in types:
    for s,y in types:
        z = tuple(i^j for i,j in zip(x,y))  # primes 3,7,11,17,19
        if z[0]!=1:
            continue
        tested += 1
        ok187 = z[2]==z[3]==1 and all(t[2]==t[3] for t in (x,y))
        # (-532/p)=(-7*19/p)=(-1/p)*(p/7)*(p/19).
        ok532 = (r*s%8 in (1,5) and z[1]==z[4]==0 and
                 all(((rr%4==3)^bool(t[1])^bool(t[4]))==0
                     for rr,t in ((r,x),(s,y))))
        covered += bool(ok187 or ok532)
assert Fraction(covered,tested)==value(polynomial(7,sets[7][0]),2)
print("independent h=7,k=2 singleton enumeration:",covered,"of",tested)
```
