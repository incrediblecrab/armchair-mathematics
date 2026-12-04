```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from fractions import Fraction
from sympy import factorint

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
allS = list(combinations(H,6))
low = int("d020b092685408064c540140c0c10140000103601220a0944404a042942019402504101a20e008010400a090340b00c1100b0081c06107021006a02802c0800a01770a0410420848808400020100005c80e1054946104011740a04a00008182020a08880c026000c3910030002288310e406620408c110f0822002412400480c0205014000901266110a0009205c88d000022115c00600a590652207102083104011140242b08088c015303440510009108a08002a810402ac800001304402080000c40214280010f251803000074088a0c1bc341101",16)
assert low.bit_count()==387
extra = {
    764:(-20384,383),1482:(-14524,271),1503:(-7876,163),1135:(-7055,607),
    751:(-6188,109),1666:(-4937,91),1487:(-4604,137),714:(-3179,37),
    1147:(-3017,27),1096:(-2692,181),1501:(-2396,53),356:(-2068,229),
    1518:(-1649,139),465:(-1496,13),1693:(-952,11),1477:(-820,13),
    269:(-731,133),179:(-731,281),526:(-688,31),1678:(-673,9),
    674:(-544,47),1265:(-401,39),1392:(-377,19),541:(-374,37),
    1190:(-311,5),64:(-238,157),1464:(-212,1),1177:(-137,1),
    1328:(-109,1),1522:(-91,8),814:(-79,9),1506:(-12,1),857:(164,43),
    841:(268,11),1357:(556,17),1043:(2203,47)}
def extra_points(i):
    return [extra[i]]+([(-12,1)] if i==1328 else []) if i in extra else []

@lru_cache(maxsize=400000)
def sf(n):
    assert n>0
    return int(prod(p for p,k in factorint(n).items() if k%2))

forbidden = set()
parameters = defaultdict(set)
orient_ok = []
points_hist = Counter()
for i,S in enumerate(allS):
    if not (low>>i&1):
        continue
    pts = extra_points(i)
    for u,v in pts:
        F = prod(u+s*v for s in S)
        assert gcd(u,v)==1 and v>0 and F>0 and isqrt(F)**2==F
    points_hist[8+2*len(pts)] += 1
    g = gcd(*(s-S[0] for s in S))
    T = tuple((s-S[0])//g for s in S)
    for sign in (1,-1):
        possible = []
        for u,v in pts:
            factors = [sign*(u+s*v) for s in S]
            if min(factors)>0 and len({sf(n) for n in factors})==1:
                possible.append((u,v))
        if possible:
            orient_ok.append((i,sign,possible))
        for k in range(1,56//T[-1]+1):
            step = sign*k
            for b in range(max(0,-step*T[-1]),57-max(0,step*T[-1])):
                U = tuple(sorted(b+step*t for t in T))
                assert U[0]>=0 and U[-1]<=56
                if not possible:
                    forbidden.add(U)
                for u,v in pts:
                    x = step*Fraction(u+S[0]*v,g*v)-b
                    parameters[x].add(i)
                for j in U:
                    parameters[Fraction(-j)].add(i)

print("rank-one complete point-count histogram (#projective Q points,curves)",sorted(points_hist.items()))
print("oriented shapes admitting all six positive nonzero factors of one class",orient_ok)
print("distinct forbidden sextuple placements",[(N,sum(U[-1]<N for U in forbidden)) for N in range(53,58)])
print("distinct affine parameters from the complete lists in all placements",len(parameters))

maxcount = -1
witness = None
hist = Counter()
for x in sorted(parameters):
    u,v = x.as_integer_ratio()
    groups = defaultdict(list)
    zeros = []
    for j in range(57):
        n = u+j*v
        if n>0:
            groups[sf(n)].append(j)
        elif not n:
            zeros.append(j)
    d,J = max(groups.items(),key=lambda z:len(z[1]),default=(1,[]))
    count = len(J)+len(zeros)
    hist[count] += 1
    if count>maxcount:
        maxcount = count
        witness = (u,v,d,sorted(J+zeros),min(parameters[x]))
    if count>=13:
        a,q = d*u,d*v
        actual = [j for j in range(57) if a+j*q>=0 and isqrt(a+j*q)**2==a+j*q]
        assert actual==sorted(J+zeros)
        print("COUNTEREXAMPLE",(57,q,a),actual,[isqrt(a+j*q) for j in actual])
print("largest attainable count per affine parameter at N=57, including zero",sorted(hist.items()))
print("maximum witness (u,v,d,square indices,source curve index)",witness)

hmap = {s:1<<j for j,s in enumerate(H)}
F = [sum(hmap[s] for s in U) for U in forbidden if all(s in hmap for s in U)]
left = Counter()
largest = []
for m in range(1<<len(H)):
    if not any(m&f==f for f in F):
        left[m.bit_count()] += 1
        if not largest or m.bit_count()>largest[0].bit_count():
            largest = [m]
        elif m.bit_count()==largest[0].bit_count():
            largest.append(m)
print("forbidden six-subsets inside H after affine reuse",len(F))
print("H subpatterns surviving by cardinality",sorted(left.items()))
print("largest surviving cardinality",largest[0].bit_count(),"number",len(largest),
      "first surviving sets",[tuple(s for s in H if m&hmap[s]) for m in largest[:8]])
```
