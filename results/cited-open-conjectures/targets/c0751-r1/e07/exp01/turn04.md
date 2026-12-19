```python
from itertools import product
from collections import Counter
from math import gcd

def mul(a,b):
    v=0
    while b:
        j=b&-b
        v ^= a << (j.bit_length()-1)
        b -= j
    return v

def rev(a,n):
    return int(format(a,f"0{n}b")[::-1],2)

def bits(a):
    while a:
        j=a&-a
        yield j.bit_length()-1
        a-=j

# x exponents in the outer grid are -5+3i; middle exponents are
# -11+2i excluding i=6. Keep these physical steps for mixed products.
def spread(a,s):
    return sum(1<<(s*i) for i in bits(a))

quad=[]
for A,B,C,D in product(range(1,16),repeat=4):
    a,b=rev(A,4),rev(B,4)
    if mul(a,C)!=mul(b,D): continue
    # In the normalized 4-position grid the physical monomial shifts
    # in the cubic identities cancel against the origins of the grids.
    # Check explicitly in physical x coordinates rather than assuming it.
    def phys(f,low,step):
        return {low+step*i for i in bits(f)}
    def pm(*ps):
        r={0}
        for p in ps:
            h=set()
            for u in r:
                for v in p:
                    h.symmetric_difference_update([u+v])
            r=h
        return r
    aa,bb=phys(a,-4,3),phys(b,-4,3)
    cc,dd=phys(C,-5,3),phys(D,-5,3)
    if pm(dd,dd,dd)!=pm({-2},aa,aa,cc): continue
    if pm(bb,bb,bb)!=pm({2},cc,cc,aa): continue
    quad.append((A,B,C,D))

mid=[v for v in range(1,4096) if not v&(1<<6)]
ends=[]
for A,B,C,D in quad:
    a,b,c,d=[spread(p,3) for p in (A,B,C,D)]
    lookup={mul(b,spread(rev(h,12),2)):h for h in mid}
    for l in mid:
        h=lookup.get(mul(a,spread(l,2)))
        if not h or mul(c,spread(h,2))!=mul(d,spread(rev(l,12),2)):continue
        # E at upper/lower extreme comes from the M--apex pairs.
        # Ehi and Elo have x = (-1-xmiddle)/2, i.e. 5-i.
        eh,el=rev(l,12),rev(h,12) # origin -6
        if mul(rev(a,10),eh)!=mul(d,rev(el,12)):continue
        if mul(rev(c,10),el)!=mul(b,rev(eh,12)):continue
        ends.append((A,B,C,D,l,h))
assert len(ends)==16107

# A primitive horizontal direction with displacement (2i,0,2W)
# between the extreme middle z rows cannot hit two different outer
# cells: outer differences have the form (3s,0,3t) with |t|<W.
# It meets at most two middle cells on each line. Thus the chord-count
# coefficient must vanish for gcd(i,W)=1. All operations below are
# on ordinary integer exponents, with coefficients reduced mod 2.
for k in (5,9,10,11):
    W=6*k+5
    admissible=sum(1<<(11+i) for i in range(-11,12) if gcd(i,W)>1)
    live=[e for e in ends if not mul(rev(e[4],12),e[5])&~admissible]
    counts=Counter(e[:4] for e in live)
    print("k",k,"horizontal extreme filter",len(ends),"->",len(live),
          "equal/unequal outer ends",sum(n for (a,b,c,d),n in counts.items() if a==b),
          sum(n for (a,b,c,d),n in counts.items() if a!=b))
    print("by outer tuple",sorted(counts.items()))
    if len(live)<=40:
        print("surviving endpoints (outer tuple, lower and upper middle x)",
              [(e[:4],tuple(-11+2*i for i in bits(e[4])),
                        tuple(-11+2*i for i in bits(e[5]))) for e in live])
```
