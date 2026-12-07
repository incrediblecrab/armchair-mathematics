```python
from itertools import product, permutations, combinations
from collections import Counter
from math import comb
import sympy as s

x = s.symbols("x")
f = s.factor_list(sum(x**j for j in range(11)), modulus=3)[1][0][0]
f = s.Poly(f, x, modulus=3)
cols = [tuple(int((s.Poly(x**j, x, modulus=3) % f).nth(i)) % 3 for i in range(5)) for j in range(11)]
E = 2047
def mask(indices):
    return sum(1 << i for i in indices)
def pts(m):
    return [i for i in range(11) if m >> i & 1]
def subs(m, k):
    return [mask(I) for I in combinations(pts(m), k)]
planes = set()
for u in product(range(3), repeat=5):
    m = mask(j for j, v in enumerate(cols) if sum(a*b for a,b in zip(u,v)) % 3 == 0)
    if m.bit_count() == 5:
        planes.add(m)
planes = sorted(planes)
H = min(planes)
R = min(subs(H, 3))
assert len(planes) == 66 and Counter(t for h in planes for t in subs(h,4)) == Counter(subs(E,4))
K = sorted(set(planes) - {H} | set(subs(H,4)))
T = subs(E,3)
A,B,C = map(pts, (R,H^R,E^H))
def image(m,p):
    return mask(p[i] for i in pts(m))
group = []
for a,b,c in product(permutations(A),permutations(B),permutations(C)):
    p = dict(zip(A+B+C,a+b+c))
    if all(image(h,p) in planes for h in planes):
        group.append(p)
def orbits(family):
    left = set(family)
    out = []
    while left:
        orb = sorted({image(min(left),p) for p in group})
        out.append(orb)
        left.difference_update(orb)
    return out
print("polynomial, H, R, generators by cyclic shifts of masks:",f.as_expr(), H,R,
      [h for h in planes if h == min(((h<<i)|(h>>(11-i))) & E for i in range(11))])
print("stabilizer order",len(group))
for label, family in [("unchanged pentads",set(planes)-{H}),("outside triples",set(T)-set(subs(H,3)))]:
    O = orbits(family)
    print(label, "(representative,size,|meet R|,|meet H|)",
          [(o[0],len(o),(o[0]&R).bit_count(),(o[0]&H).bit_count()) for o in O])
for a in range(5,13):
    old = new = near = 0
    examples = []
    for t in range(4):
        for b in range(a+1):
            vals=[]
            for rel,hs in [(False,planes),(True,K)]:
                z={h:(4 if h&R==R else 0) if rel and h&H==h else 5 if h==H else b for h in hs}
                V=a**4-sum(v**4 for v in z.values())
                Q=comb(a-1,4)-sum(comb(v,4) for v in z.values())
                for u in T:
                    n=3 if u==R else 0 if u&H==u else t
                    incident=[z[h] for h in hs if u&h==u]
                    V-=4*(a-sum(incident))*n**3+3*(len(incident)-1)*n**4
                    if n==3: Q+=1-a+sum(incident)-3*(len(incident)-1)
                vals.append((V,Q))
            (v,q),(w,p)=vals
            assert (w-v,p-q)==(194,3)
            if v>=-193 and q<=-4:
                near+=1
                if len(examples)<3: examples.append((t,b,w,p))
                # A necessary interval cut: on [pair,E], incident triple complements are disjoint.
                if all(sum(3 if u==R else 0 if u&H==u else t for u in T if u&i==i)<=a for i in subs(E,2)):
                    new+=1
    print("uniform outside, a/filter/pass pair-to-E/examples:",a,near,new,examples)
```
