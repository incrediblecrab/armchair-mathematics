```python
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd, factorial, prod

F = 2**24 * 3 * 63 * 255 * 4095
T = 211341312
J = 4245696
cut = Q(89,325)
def counts(rows):
    a = Counter()
    for o,c,k in rows:
        a[o] += Q(k,c)
    assert sum(a.values()) == 1
    return dict(a)
tables = {
    T:counts([(1,T,1),(2,3072,1),(2,258048,1),(3,648,1),(3,1512,1),
              (4,64,1),(4,1536,1),(4,3584,1),(6,24,1),(6,72,1),
              (7,49,1),(7,1176,3),(8,32,2),(9,54,3),(12,12,1),
              (13,13,3),(14,56,3),(18,18,3),(21,21,3),(28,28,3)]),
    J:counts([(1,J,1),(2,576,1),(3,162,2),(3,729,1),(3,5832,2),
              (4,96,2),(6,18,2),(6,72,2),(7,7,1),(8,8,2),
              (9,27,3),(12,12,2),(13,13,2)]),
    F:{1:Q(16777216,197358525),3:Q(5312,25515),5:Q(16,225),
       7:Q(16,147),9:Q(4,27),13:Q(1,13),15:Q(4,45),
       17:Q(2,17),21:Q(2,21)}}
assert all(sum(tab.values())==1 for tab in tables.values())
def captest(g,n):
    tab = tables[g]
    lo = sum(m for o,m in tab.items() if n%o)
    if g==F and n%7==0 and n%49:
        lo += sum(tab[o]/2 for o in (7,21) if n%o==0)
    return lo

# All three orders divide |F4(2)|. Generate every simple Lie type
# allowed by the defining-characteristic part, then filter by full order.
# Nontrivial derived groups of nonsimple small parameters are aliases or Tits.
def candidates():
    for d in range(5,11):
        yield "A"+str(d),factorial(d)//2,4 if d==6 else 2,[]
    yield "J2",604800,2,[]
    yield "Tits",17971200,2,[]
    for p,e in [(2,24),(3,6),(5,2),(7,2),(13,1),(17,1)]:
        for f in range(1,e+1):
            q = p**f
            for d in range(2,9):
                if f*d*(d-1)//2>e:
                    continue
                for ep in ((1,) if d==2 else (1,-1)):
                    if (d==2 and q<4) or (ep==-1 and d==3 and q==2):
                        continue
                    z = gcd(d,q-ep)
                    n = q**(d*(d-1)//2)*prod(q**i-ep**i for i in range(2,d+1))//z
                    tor = [(q**d-ep**d)//((q-ep)*z)]
                    if d==2:
                        tor.append((q-1)//z)
                    yield f"{'L' if ep==1 else 'U'}{d}({q})",n,z*f*(2 if d>=3 else 1),tor
            for r in range(2,5):
                if f*r*r<=e and (r,q)!=(2,2):
                    z = gcd(2,q-1)
                    n = q**(r*r)*prod(q**(2*i)-1 for i in range(1,r+1))//z
                    for typ in (("B","C") if p!=2 and r>=3 else ("C",)):
                        yield f"{typ}{r}({q})",n,z*f*(2 if r==2 and p==2 else 1),[(q**r+j)//z for j in (-1,1)]
            for r in range(4,6):
                if f*r*(r-1)<=e:
                    for ep in (1,-1):
                        z = gcd(4,q**r-ep)
                        n = q**(r*(r-1))*(q**r-ep)*prod(q**(2*i)-1 for i in range(1,r))//z
                        yield f"{'D' if ep==1 else '2D'}{r}({q})",n,z*f*(6 if r==4 and ep==1 else 2),[]
            if 6*f<=e and q>2:
                yield f"G2({q})",q**6*(q*q-1)*(q**6-1),f*(2 if p==3 else 1),[]
            if 12*f<=e:
                yield f"3D4({q})",q**12*(q**8+q**4+1)*(q**6-1)*(q*q-1),3*f,[]
            if p==2 and f%2 and f>=3:
                yield f"Sz({q})",q*q*(q*q+1)*(q-1),f,[]
            if p==3 and f%2 and f>=3:
                yield f"2G2({q})",q**3*(q**3+1)*(q-1),f,[]
            # For F4, 2F4 (q>=8) and the E types, the least defining
            # characteristic part is already too big, except F4(2) itself.

def possible(g,n,tor):
    if n>=g or g%n:
        return False
    if g!=F:
        return all(o in tables[g] for o in tor)
    return all(o//(o&-o) in tables[F] for o in tor)

# For PSL2(q) use all torus and unipotent element orders in the socle;
# if the outer order divides a, then x^a belongs to the socle.
def l2test(g,q,a):
    p = next(p for p in (2,3,5,7,13,17) if q%p==0)
    z = gcd(2,q-1)
    def can(o):
        t = o//gcd(o,a)
        return t==p or ((q-1)//z)%t==0 or ((q+1)//z)%t==0
    return sum(m for o,m in tables[g].items() if not can(o))

# Some numerical lower bounds apply to every embedding but differ
# between the socle and its extension; take the smaller one.
special = {
    (F,"C4(2)"):Q(14305,45864),
    (F,"2D4(2)"):min(Q(1139,3822),Q(2080327,5503680)),
    (F,"G2(4)"):Q(8273,22491),
    (F,"3D4(2)"):Q(7883,23800),
    (J,"L3(3)"):min(Q(84277,163296),Q(751,2268)),
    (J,"U3(3)"):min(Q(1675,4212),Q(1441,4212)),
    (T,"L3(3)"):sum(tables[T][o] for o in (7,9,14,18,21,28)),
    (T,"U3(3)"):sum(tables[T][o] for o in (9,13,18))}
def ff3_obstruction(g,name):
    # An elementary abelian 3^3 in PSL2(27) is acted on irreducibly
    # by 13. Its nontrivial weight spaces in characteristic 2 therefore
    # occur in orbits of length 13, exceeding dimension 8 in 3D4(2).
    return g==T and name=="L2(27)"

for g,title in [(T,"3D4(2)"),(J,"G2(3)"),(F,"F4(2)")]:
    cand = [(s,n,a,tor) for s,n,a,tor in candidates()
            if possible(g,n,tor) and not ff3_obstruction(g,s)]
    single = []
    for s,n,a,tor in cand:
        cap = gcd(g,n*a)
        lo = captest(g,cap)
        if s.startswith("L2("):
            q = int(s[3:-1])
            lo = max(lo,l2test(g,q,a))
        lo = max(lo,special.get((g,s),0))
        single.append((lo,s))
    print(title,"single simple socle candidates incl. aliases",len(single),
          "weakest",sorted(single)[:4],flush=True)
    assert min(single)[0]>cut

    # No simple factor has only primes 2,3. A factor containing 13
    # (or 17 in F4) cannot commute with an involution from a second
    # factor. In F4, 5 in one factor cannot commute with 7 in another.
    # This leaves at most two factors, by the parent 5- and 7-parts.
    multiple = []
    for (s,n,a,_),(t,m,b,_) in combinations_with_replacement(cand,2):
        if g%(n*m) or any((n*m)%p==0 for p in (13,17)):
            continue
        if n%5==0 and m%7==0 or n%7==0 and m%5==0:
            continue
        if g==J:
            # C_J(7)=7 and every factor avoiding 13 contains 7.
            assert n%7==m%7==0
            continue
        if g==T:
            assert n%7==m%7==0
            if (1176//7)%n or (1176//7)%m:
                continue
            assert n==m==168
            lo = Q(53,117)
        else:
            lo = captest(g,gcd(g,2*n*m*a*b))
        multiple.append((lo,s,t))
    print(title,"multiple simple factors",min(multiple) if multiple else "impossible",flush=True)
    assert not multiple or min(multiple)[0]>cut

    if g==F:
        loc = [("defining prime: parabolic",Q(676499,1461915))]
        for p,rmax,cc in [(3,5,[46656,4354560]),(5,2,[3600]),
                           (7,2,[1176]),(13,1,[13]),(17,1,[17])]:
            for r in range(1,rmax+1):
                gl = prod(p**r-p**i for i in range(r))
                for c in cc:
                    if c%p**r:
                        continue
                    cap = gcd(F,c*gl)
                    for l,cl in [(7,1176),(13,13),(17,17)]:
                        if gl%l and cl%p**r:
                            while cap%l==0:
                                cap//=l
                    loc.append((f"normal {p}^{r}",captest(F,cap)))
    elif g==T:
        loc = [("defining prime: parabolic",Q(7505,17199)),
               ("normal 3, C=1512: N=S3 x L2(8)",Q(84913,163072)),
               ("normal 3, C=648",captest(T,1296)),
               ("normal 3^r, r>=2",Q(355,637)),
               ("normal 7, C=49",captest(T,6*49)),
               ("normal 7, C=1176",captest(T,2352)),
               ("normal 7^2",captest(T,1176)),("normal 13",captest(T,52))]
    else:
        loc = [("defining prime: parabolic",Q(1501,2912)),
               ("normal 2^r with 7",Q(101,234)),("normal 2^r without 7",Q(27,91)),
               ("normal 7",captest(J,42)),("normal 13",captest(J,78))]
    weakest = min((m,s) for s,m in loc)
    lo = min(min(single)[0],weakest[0],min(multiple)[0] if multiple else 1)
    d = g*lo
    assert weakest[0]>cut and d.denominator==1
    print(title,"weakest elementary-abelian-normal-subgroup bound",weakest,
          "uniform bound",lo,"D >=",d,"325D-89|G| >=",325*d-89*g,flush=True)

# Exact derangement counts for the full triality maximal list, with the
# parabolic degrees independently recovered from |B| and rank-one indices.
B = 4096*7
triality = {T//(9*B):Q(7505,17199),T//(3*B):Q(29522,51597),
            17472:Q(284261,366912),69888:Q(84913,163072),
            89856:Q(323095,539136),163072:Q(197139,326144),
            179712:Q(3346547,4313088),4064256:Q(12246095,16257024)}
for n,delta in sorted(triality.items()):
    d = T*delta
    assert d.denominator==1 and T%n==0
    print("3D4(2) degree",n,"exact D",d,"delta",delta,"margin",325*d-89*T)
tits = 17971200
d = (Q(3,25)+Q(2,13))*tits
print("Tits line control",d,Q(d,tits),325*d-89*tits)
```
