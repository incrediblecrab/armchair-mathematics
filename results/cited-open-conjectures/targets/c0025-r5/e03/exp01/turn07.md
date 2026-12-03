```python
from fractions import Fraction as Q
from math import gcd, factorial, prod
from collections import Counter
from sympy import factorint

# Screen every possible almost-simple stabilizer of F4(2), without
# assuming that every abstract simple section actually embeds.
G = 2**24 * 3 * 63 * 255 * 4095
fac = {int(p):int(e) for p,e in factorint(G).items()}
target = Q(89,325)
sm = {1:Q(16777216,197358525),3:Q(5312,25515),5:Q(16,225),
      7:Q(16,147),9:Q(4,27),13:Q(1,13),15:Q(4,45),
      17:Q(2,17),21:Q(2,21)}
assert sum(sm.values())==1
def order_bound(n):
    lo = sum(m for o,m in sm.items() if n%o)
    if n%7==0 and n%49:
        # The two order-seven subgroup types are rationally distinct.
        # Each accounts for half the 7-mass and half the 21-mass.
        lo += sum(sm[o]/2 for o in (7,21) if n%o==0)
    return lo

sections = []
def add(name,n,out,cyclic=()):
    if n==G or G%n:
        return
    sections.append((name,n,out))
    assert all(n%o==0 for o in cyclic), (name,n,cyclic)
    # Any explicitly known odd element order outside sm rules out even
    # the simple group, not just one possible extension of it.
    bad = sorted(o for o in cyclic if o%2 and o not in sm)
    possible_order = gcd(G,n*out)
    lo = order_bound(possible_order)
    if bad or lo<=target:
        print(name,"|S|",n,"outer bound",out,"odd orders certifying nonembedding",bad,
              "if embedded: delta >=",lo, "margin >=",325*G*lo-89*G,flush=True)

for d in range(5,11):
    add("A"+str(d),factorial(d)//2,4 if d==6 else 2)
add("J2",604800,2)
add("Tits",17971200,2)
for p,e in fac.items():
    for f in range(1,e+1):
        q = p**f
        for d in range(2,9):
            if f*d*(d-1)//2>e:
                continue
            for sign in ([1] if d==2 else [1,-1]):
                if (d==2 and q<4) or (sign==-1 and d==3 and q==2):
                    continue
                z = gcd(d,q-sign)
                n = q**(d*(d-1)//2)*prod(q**i-sign**i for i in range(2,d+1))//z
                # A determinant-one Singer torus, modulo scalar matrices.
                singer = (q**d-sign**d)//((q-sign)*z)
                # For PSL2 also use the other torus; unipotents have order p.
                cyc = [singer,p]
                if d==2:
                    cyc += [(q-1)//z,(q+1)//z]
                cyc += [o//(o&-o) for o in list(cyc)]
                add(("L" if sign==1 else "U")+str(d)+"("+str(q)+")",
                    n,z*f*(2 if d>=3 else 1),cyc)
        for r in range(2,6):
            if f*r*r>e or (r==2 and q==2):
                continue
            n = q**(r*r)*prod(q**(2*i)-1 for i in range(1,r+1))//gcd(2,q-1)
            for typ in (["C","B"] if p!=2 and r>=3 else ["C"]):
                tor = [(q**r+j)//gcd(2,q-1) for j in (-1,1)]
                cyc = [o//(o&-o) for o in tor]
                add(typ+str(r)+"("+str(q)+")",n,
                    gcd(2,q-1)*f*(2 if r==2 and p==2 else 1),cyc)
        for r in range(4,7):
            if f*r*(r-1)>e:
                continue
            for eps in [1,-1]:
                z = gcd(4,q**r-eps)
                n = (q**(r*(r-1))*(q**r-eps)*
                     prod(q**(2*i)-1 for i in range(1,r)))//z
                add(("D" if eps==1 else "2D")+str(r)+"("+str(q)+")",n,
                    z*f*(6 if r==4 and eps==1 else 2))
        if f*6<=e and q>2:
            add("G2("+str(q)+")",q**6*(q**2-1)*(q**6-1),
                f*(2 if p==3 else 1))
        if f*12<=e:
            add("3D4("+str(q)+")",q**12*(q**8+q**4+1)*(q**6-1)*(q**2-1),3*f)
        if p==2 and f%2 and f>=3:
            add("Sz("+str(q)+")",q*q*(q*q+1)*(q-1),f)
            if 12*f<=e:
                add("2F4("+str(q)+")",q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1),f)
        if p==3 and f%2 and f>=3:
            add("2G2("+str(q)+")",q**3*(q**3+1)*(q-1),f)
# F4(2) itself is not a proper subgroup. Larger F4 and the E types
# already require more defining-characteristic prime power than divides G.
print("F4(2) factorization",fac,"simple-section order scan, aliases retained:",
      [s for s,n,out in sections],flush=True)
print("Possible primes in the outer automorphism orders:",
      sorted({p for s,n,out in sections for p in factorint(out)}),flush=True)

# A radical-free H with several simple socle factors cannot acquire
# primes >=5 by permuting isomorphic factors: at most two can repeat.
# Also, no two factors can commute if that produces odd order 35 or
# even order 26 or 34 (13 and 17 have centralizers 13 and 17).
multi = []
def products(start,ns,order,outer):
    for i in range(start,len(sections)):
        s,n,out = sections[i]
        if G%(order*n):
            continue
        if ns and (n%13==0 or n%17==0 or order%13==0 or order%17==0):
            continue
        if (order%5==0 and n%7==0) or (order%7==0 and n%5==0):
            continue
        names = ns+[s]
        counts = Counter(names)
        assert max(counts.values())<=2
        k = order*n
        outprod = outer*out
        # Treating aliases as different names could underestimate the
        # 2-part of the permutation bound. It cannot change any odd order.
        if len(names)>=2:
            upper = gcd(G,k*outprod*2**len(names))
            multi.append((order_bound(upper),names))
        products(i,names,k,outprod)
products(0,[],1,1)
if multi:
    print("Multiple-factor socles: minimum certified lower bound",min(multi),flush=True)
    assert min(multi)[0]>target

# p-local maximals: a normal elementary abelian E embeds the quotient
# N(E)/C(E) in GL(rank(E),p). A 7-centralizer has just one factor 3;
# a 13- or 17-centralizer has no factors 2,3,5,7.
def gl(r,p):
    return prod(p**r-p**i for i in range(r))
for p,rmax,centralizers in [(3,5,[46656,4354560]),(5,2,[3600]),
                             (7,2,[1176]),(13,1,[13]),(17,1,[17])]:
    vals = []
    for r in range(1,rmax+1):
        for c in centralizers:
            if c%(p**r):
                continue
            cap = gcd(G,c*gl(r,p))
            for l,cl in [(7,1176),(13,13),(17,17)]:
                if gl(r,p)%l and cl%p**r:
                    while cap%l==0:
                        cap//=l
            vals.append(order_bound(cap))
    assert vals
    print("normal elementary abelian",p,"rank <=",rmax,
          "uniform lower bound",min(vals),"integer margin >=",325*G*min(vals)-89*G,
          flush=True)

# Complete the involution-centralizer inclusion in G2(3) directly:
# an element centralizes a conjugate involution iff its centralizer is even.
g = 4245696
missing = [(3,729,1),(7,7,1),(9,27,3),(13,13,2)]
d = sum(m*(g//c) for _,c,m in missing)
print("G2(3)/C(2A), degree",g//576,"missing (order,centralizer,multiplicity)",
      missing,"D",d,"delta",Q(d,g),"margin",325*d-89*g,flush=True)
```
