```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb, factorial
from fractions import Fraction

# Sum the labeled-copy choices over the deficient A4 supports BEFORE
# testing the minor. Seek an all-multiplicity certificate for two
# directions at once by identifying the exact conditional row polynomial.
T = ((0,2),(0,3),(0,5),(3,5))
a,b,c,d = range(4)
unit = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
zero = (0,)*4
boundary = {(0,6)} | {(i,i+1) for i in range(6)}

def cross(x,y):
    i,k=x; j,l=y
    return i<j<k<l or j<i<l<k

@cache
def ptolemy(x):
    if x in boundary: return {zero:1}
    if x in T: return {unit[T.index(x)]:1}
    i,k=x
    h,(j,l)=next((h,y) for h,y in enumerate(T) if cross(x,y))
    arc=lambda u,v:tuple(sorted((u,v)))
    out=Counter()
    for r,s in ((arc(i,j),arc(k,l)),(arc(i,l),arc(k,j))):
        for f,v in ptolemy(r).items():
            for g,w in ptolemy(s).items():
                out[tuple(f[t]+g[t]-int(h==t) for t in range(4))]+=v*w
    return out

minimal = [(((1,4),(1,6),(4,6)),range(4)),
           (((1,6),(2,4),(4,6)),range(4)),
           (((2,4),(2,6),(4,6)),(0,))]
X=sorted(set(combinations(range(7),2))-boundary-set(T))
obstructed={}
for k in (3,4):
    for S in combinations(X,k):
        if any(cross(x,y) for x,y in combinations(S,2)):continue
        js={j for F,J in minimal if set(F)<=set(S) for j in J}
        if js:obstructed[S]=js
active=sorted(set(x for S in obstructed for x in S))
den={};num={}
for x in active:
    E=ptolemy(x)
    den[x]=tuple(-min(f[i] for f in E) for i in range(4))
    num[x]={tuple(f[i]+den[x][i] for i in range(4)):w for f,w in E.items()}

# Each nontrivial copy chooses exactly one base color b,c,d. A marked
# cell contributes a; an unmarked cell contributes either 1 or 1+b,
# depending only on the copy, not its selected color. Recover that
# representation from the Ptolemy numerator instead of assuming it.
rep={}
for x in active:
    if num[x]=={zero:1,unit[b]:1}:
        rep[x]=None
        continue
    choices=[]
    for mask,decor in product(range(8),range(2)):
        P=Counter()
        for col in range(3):
            f=list(unit[col+1])
            mark=(mask>>col)&1
            f[a]+=mark; P[tuple(f)]+=1
            if decor and not mark:
                f[b]+=1;P[tuple(f)]+=1
        if P==num[x]:choices.append((mask,decor))
    assert len(choices)==1,(x,choices,num[x])
    rep[x]=choices[0]

masks=sorted({v[0] for v in rep.values() if v is not None},key=int.bit_count)
assert all((l&r)==l for l,r in zip(masks,masks[1:]))
print("Ptolemy numerator certificate, base color order b,c,d; mask marks the cells contributing a:")
for x in active:
    print(x,"denominator exponents",den[x],"mask/decor",rep[x])
print("nested masks",masks,"so sorting copies makes EVERY marked-cell column monotone")

# For base-color counts (B0,C,D), the coefficient-generating polynomial
# H(t,u) is the marked/unmarked permanent with columns repeated B0,C,D
# times, divided by B0!C!D!, times (1+u) for each 13 copy. Marked cells
# have y_j=t; unmarked cells have x_i=1+u on decorated rows, 1 otherwise.
# The monotone-column permanent theorem makes H real stable. At fixed
# C,D the count B0 is forced. Thus [u^(B-B0)]H is the whole a-row and
# [t^A]H is the whole b-row after b^B0 is stripped. This certificate
# covers arbitrary nonnegative copy counts, not only the checks below.
def literal(xs):
    P={zero:1}
    for x in xs:
        Q=Counter()
        for f,v in P.items():
            for g,w in num[x].items():
                Q[tuple(i+j for i,j in zip(f,g))]+=v*w
        P=Q
    return P

def conditional(xs):
    # Independently sum assignments by (numbers of c,d, marks, eligible
    # decorations). This computes the permanent with identical columns
    # already divided out; do not identify a deficient fiber with a row.
    P={(0,0,0,0):1}
    singleton=sum(rep[x] is None for x in xs)
    for x in xs:
        R=rep[x]
        if R is None:continue
        mask,dec=R; Q=Counter()
        for col in range(3):
            mk=(mask>>col)&1
            for (C,D,A,E),v in P.items():
                Q[C+(col==1),D+(col==2),A+mk,E+dec*(1-mk)]+=v
        P=Q
    out=Counter()
    for (C,D,A,E),v in P.items():
        B0=len(xs)-singleton-C-D
        for k in range(E+singleton+1):
            out[A,B0+k,C,D]+=v*comb(E+singleton,k)
    return out

@cache
def validate(xs):
    P=literal(xs)
    assert P==conditional(xs)
    den0=tuple(sum(den[x][i] for x in xs) for i in range(4))
    counts=[0,0];mins=[None,None]
    for j in (a,b):
        for f,L in P.items():
            mid=tuple(v+(i==j) for i,v in enumerate(f))
            end=tuple(v+2*(i==j) for i,v in enumerate(f))
            if end not in P:continue
            M,R=P.get(mid,0),P[end]
            assert M*M>=L*R
            counts[j]+=1
            h=tuple(v-w for v,w in zip(mid,den0))
            z=(Fraction(M*M,L*R),xs,h,(L,M,R))
            if mins[j] is None or z<mins[j]:mins[j]=z
    return counts,mins

tot=Counter();tested=0;best=[None,None]
for S,js in obstructed.items():
    for m in product(range(1,5),repeat=len(S)):
        if sum(m)>10:continue
        xs=tuple(x for x,k in zip(S,m) for _ in range(k))
        counts,z=validate(xs);tested+=1
        for j in (a,b):
            tot[j]+=counts[j]
            if z[j] and (best[j] is None or z[j]<best[j]):best[j]=z[j]
print("independent equality checks of full coefficient dictionaries",tested,
      "positive-endpoint triples",dict(tot))
for j,z in enumerate(best):
    print("sample minimum",T[j],z[0],"powers",sorted(Counter(z[1]).items()),
          "Laurent center",z[2],"triple",z[3])
print("all-power results on previously nonsplitting exact support/directions:",
      sum(len(js & {a,b}) for js in obstructed.values()),"of",
      sum(map(len,obstructed.values())))
for S,js in obstructed.items():
    print("support",S,"still not settled by splitting or this permanent",
          [T[j] for j in sorted(js-{a,b})])
```
