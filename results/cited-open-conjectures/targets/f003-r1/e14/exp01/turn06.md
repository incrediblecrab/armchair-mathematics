```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, lcm, prod
from sympy.combinatorics import Permutation, PermutationGroup

# Complete the S12 fusion *constraints* using the permutation character on
# Fischer transpositions. Unequal power signatures prove nonfusion; equal
# signatures alone will never be used to assert fusion.
#
# Turn 5 determined the four commuting-block shapes and their fiber sizes.
# For the matching shape, a product ab of two disjoint transpositions
# centralizes a Fischer transposition t only if a and b both do:
# otherwise ab is central in <a,b,t> and (bt)^3=ab(at)^3=ab != 1,
# while bt would have order 3. Thus interchanging two matched blocks
# by a double transposition swaps the two points in the fiber. Its
# stabilizer is 2^6:A6, not the full matching stabilizer.
#
# For the singleton shape, its stabilizer H has index <=5040 and contains
# no single 3-cycle: an involution centralizing such a cycle lies in the
# Omega7(3) factor (turn 4), hence centralizes its three transpositions.
# Use the standard classification of primitive groups of degrees <=12.
# The following bounds for proper transitive projections not containing
# A_m include the imprimitive groups. If a projection contains A_m,
# its kernel on the remaining letters is normal there and avoids
# 3-cycles, hence is trivial (m>=6). Two orbits/blocks of size 6
# therefore give at most 2*max(720,120^2). For primitive degree 12
# the only group of order >=95040 other than A12,S12 is M12, in its
# unique S12-conjugacy class. Thus the 5040 points are ONE coset orbit.
minH = factorial(12)//5040
bounds = {7:168, 8:1344, 9:1296, 10:28800, 11:7920}
assert all(B*factorial(12-m)<minH for m,B in bounds.items())
assert max(factorial(6)*factorial(5), 2*120**2, 2*720)<minH
assert all(factorial(d)**(12//d)*factorial(12//d)<minH for d in (2,3,4))

def parts(n, cap=None):
    if n==0:
        yield ()
        return
    for j in range(min(n,n if cap is None else cap),0,-1):
        for r in parts(n-j,j):
            yield (j,)+r

P=list(parts(12))
def typ(a):
    mask=set(range(len(a))); lengths=[]
    while mask:
        i=next(iter(mask)); j=i; d=0
        while j in mask:
            mask.remove(j); d+=1; j=a[j]
        assert j==i
        lengths.append(d)
    return tuple(sorted(lengths,reverse=True))
def z(mu):
    return prod(j**v*factorial(v) for j,v in Counter(mu).items())
def div(a,b):
    v,r=divmod(a,b)
    assert r==0
    return v
def power(mu,b):
    return tuple(sorted((j//gcd(j,b) for j in mu for _ in range(gcd(j,b))),
                        reverse=True))
def join(a,b): return tuple(sorted(a+b,reverse=True))

# Build M12 independently through the Witt design, not by inserting a
# proposed cycle distribution. M11 fixes letter 11 in zero-based notation.
g1=Permutation(list(range(1,11))+[0,11])
g2=Permutation(11)(2,6,10,7)(3,9,4,5)
M11=PermutationGroup(g1,g2)
assert M11.order()==7920
todo=set(combinations(range(11),5))
while todo:
    start=min(todo); orbit={start}; queue=[start]
    while queue:
        x=queue.pop()
        for g in (g1,g2):
            y=tuple(sorted(g(i) for i in x))
            if y not in orbit:
                orbit.add(y); queue.append(y)
    if len(orbit)==66: break
    todo-=orbit
assert len(orbit)==66
full=(1<<12)-1
half=[(1<<11)+sum(1<<x for x in B) for B in orbit]
design=set(half)|{full^b for b in half}
assert len(design)==132
assert all(sum(b & t==t for b in design)==1
           for A in combinations(range(12),5) for t in [sum(1<<x for x in A)])

# Find an automorphism moving the twelfth letter. Compare restricted
# incidences at every extension, then check all 132 blocks at the leaf.
base=(11,0,1,2,3,4,5,6,7,8,9,10)
def traces(tup):
    return Counter(sum(((b>>x)&1)<<i for i,x in enumerate(tup)) for b in design)
ref=[traces(base[:k]) for k in range(13)]
def extend(images):
    k=len(images)
    if traces(images)!=ref[k]: return None
    if k==12:
        a=dict(zip(base,images))
        return Permutation([a[i] for i in range(12)])
    for i in range(12):
        if i not in images:
            g=extend(images+(i,))
            if g is not None: return g
g3=extend((0,11,1,2,3))
assert g3 is not None
W=PermutationGroup(g1,g2,g3)
assert W.order()==minH
hW=Counter(typ(a) for a in W.generate_schreier_sims(af=True))

# Cycle inventories of the three other stabilizers, computed in their
# actual 12-letter actions. On an l-cycle of blocks the product of
# the l internal permutations controls all induced cycle lengths.
def wreath(b,m,even_top):
    fact=factorial(b)
    ans=Counter()
    for nu in parts(m):
        if even_top and (m-len(nu))%2: continue
        acc={():div(factorial(m),z(nu))}
        for l in nu:
            tmp=Counter()
            for mu in parts(b):
                wt=fact**(l-1)*div(fact,z(mu))
                packet=tuple(l*x for x in mu)
                for t,v in acc.items(): tmp[join(t,packet)]+=v*wt
            acc=tmp
        ans.update(acc)
    return ans
h2=Counter()
for a in parts(10):
    for b in parts(2):
        h2[join(a,b)]+=div(factorial(10)*2,z(a)*z(b))
Hs=[h2,wreath(4,3,False),wreath(2,6,True),hW]
ind=[div(factorial(12),sum(H.values())) for H in Hs]
assert ind==[66,5775,20790,5040]

def fixed(mu):
    return tuple(div(z(mu)*H[mu],sum(H.values())) for H in Hs)
D={mu:sum(fixed(mu)) for mu in P}
one=(1,)*12
assert D[one]==31671 and D[(2,)+(1,)*10]==3511
assert D[(2,2)+(1,)*8]==695 and D[(3,)+(1,)*9]==351
print("Verified Fischer S12 orbit indices:",ind)
print("Fixed Fischer transpositions for powers of order 3:",
      [(j,D[(3,)*j+(1,)*(12-3*j)]) for j in range(1,5)])

# Recompute the local coefficients exactly, retaining for each source
# the largest count at a nonidentity prime-order power of that source.
@cache
def mn(beta,mu):
    if not mu: return int(beta==tuple(range(11,-1,-1)))
    r=mu[0]; total=0
    for b in beta:
        a=b-r
        if a>=0 and a not in beta:
            nxt=tuple(sorted((set(beta)-{b})|{a},reverse=True))
            total+=(-1)**sum(a<x<b for x in beta)*mn(nxt,mu[1:])
    return total
betas=[tuple(11-i+(lam[i] if i<len(lam) else 0) for i in range(12)) for lam in P]
cols={mu:[mn(beta,mu) for beta in betas] for mu in P}
def coeff(mu,h):
    v=Fraction(factorial(12),z(mu)**2)*sum(
        Fraction(a*a*c,d) for a,c,d in zip(cols[mu],cols[h],cols[one]))
    assert v.denominator==1 and v>=0
    return int(v)

for n in (6,12,18,24):
    ds=[b for b in range(1,n) if n%b==0]
    buckets=defaultdict(list)
    for mu in P:
        if lcm(*mu)!=n: continue
        sig=tuple(D[power(mu,b)] for b in ds)
        k,b=max((coeff(mu,power(mu,b)),b) for b in (n//2,n//3))
        assert k>0
        buckets[sig].append((".".join(map(str,mu)),b,k))
    print("order",n,"exponents for fixed-point signature",ds,
          "distinct ambient images AT LEAST",len(buckets))
    for sig,loc in sorted(buckets.items()):
        print(" ",sig,"<- (S12 type, exponent, exact local k)",loc)
```
