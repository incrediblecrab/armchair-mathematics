```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations

bit = [0] + [1 << i for i in range(31)]
V = (1 << 31)-1
spaces = [{0}]
for k in range(5):
    out = set()
    for A in spaces[-1]:
        pts = [0] + [x for x in range(1,32) if A & bit[x]]
        for x in range(1,32):
            if not A & bit[x]:
                out.add(A | sum(bit[x^y] for y in pts))
    spaces.append(out)
hyp = sorted(spaces[4])
def invariant(E):
    return tuple(sorted((E&H).bit_count() for H in hyp))
def prep(E):
    counts = [32**((E&H).bit_count()) for H in hyp]
    colors = [None] + [(bool(E&bit[x]),sum(a for a,H in zip(counts,hyp) if H&bit[x])) for x in range(1,32)]
    by = defaultdict(list)
    for x in range(1,32): by[colors[x]].append(x)
    order = [0]
    for x in sorted(range(1,32),key=lambda x:len(by[colors[x]])):
        if x not in order: order += [x^y for y in order]
    return colors,by,[colors[x] for x in order]
def iso(P,Q):
    c,b,s=P; C,B,_=Q
    if b.keys()!=B.keys() or any(len(b[k])!=len(B[k]) for k in b):return False
    def rec(pts):
        n=len(pts)
        if n==32:return True
        for x in B[s[n]]:
            if x in pts:continue
            add=[y^x for y in pts]
            if [C[z] for z in add]==s[n:2*n] and rec(pts+add):return True
        return False
    return rec([0])

rep=[[0]]
for n in range(1,16):
    seen=set(); tab=defaultdict(list); R=[]
    for A in rep[-1]:
        for x in bit[1:]:
            T=A|x
            if T==A or T in seen:continue
            seen.add(T);p=prep(T);group=tab[invariant(T)]
            if not any(iso(p,q) for q in group):
                group.append(p); R.append(T)
    rep.append(R)
# Independent gamma calculation directly by flag f, then inclusion-exclusion.
lower={A:[B for B in spaces[k-1] if A&B==B] for k in range(1,6) for A in spaces[k]}
def gamma(E):
    if any((H&E)==E for H in hyp):return None
    F=[[0]]+[[A for A in spaces[k] if all((E&A)&~B for B in lower[A])] for k in range(1,5)]
    @lru_cache(None)
    def chains(mask,A):
        if not mask:return 1
        k=mask.bit_length()
        return sum(chains(mask^(1<<(k-1)),B) for B in F[k] if B&A==B)
    def beta(m):
        j=m; ans=0
        while True:
            ans+=(-1)**((m^j).bit_count())*chains(j,V)
            if not j:return ans
            j=(j-1)&m
    return beta(15),beta(14)+beta(13)+beta(11),beta(10)
P=[(E,g) for R in rep for A in R for E in [A,V^A] if (g:=gamma(E)) is not None]
print('orbits',len(P))
print('largest gamma(-1)',max((a-b+c,E,(a,b,c)) for E,(a,b,c) in P))
print('least discriminant',min((b*b-4*a*c,E,(a,b,c)) for E,(a,b,c) in P))
print('least normalized discriminant',min((Fraction(b*b-4*a*c,b*b),E,(a,b,c)) for E,(a,b,c) in P))
```
