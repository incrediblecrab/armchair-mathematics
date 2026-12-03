```python
from itertools import product
from math import gcd, lcm, prod
from fractions import Fraction as F
from collections import Counter
import random, shutil, importlib.util
from sympy.combinatorics import Permutation, PermutationGroup

print("Optional local backends:",
      {x: shutil.which(x) for x in ("sage","gap","dreadnaut","bliss")},
      {x: bool(importlib.util.find_spec(x)) for x in ("libgap","pynauty","igraph","mmgroup")})

# Extended binary Golay code: finite coordinates 0..22, parity coordinate 23.
n = 23
P = tuple(range(n))
I = bytes(P)
poly = sum(1 << i for i in (0,1,5,6,7,9,11))
basis = [poly << j for j in range(12)]
code = {0}
for b in basis:
    code |= {x ^ b for x in code}
heps = sorted(x for x in code if x.bit_count() == 7)
assert len(heps) == 253
def pts(m):
    return [i for i in P if m >> i & 1]
def move(m,p):
    return sum(1 << p[i] for i in pts(m))
def preserves(p):
    return all(move(b,p) in code for b in basis)

# Extend a heptad bijection and the image of one outside point. Each
# outside pair is distinguished, relative to its first point, by the
# triples in the heptad that occur in a block through that pair.
def signatures(B, o):
    return {i: tuple(sorted(H & B for H in heps
                            if H>>o&1 and H>>i&1 and (H&B).bit_count()==3))
            for i in P if not B>>i&1 and i!=o}
rng = random.Random(631)
S = heps[0]
s = pts(S)
o = next(i for i in P if i not in s)
src = signatures(S,o)
assert len(set(src.values())) == 15
def random_M23(fix0=False):
    while True:
        B = rng.choice(heps)
        if fix0 and (B^S)&1:
            continue
        b = pts(B)
        rng.shuffle(b)
        if fix0 and 0 in s and b[s.index(0)] != 0:
            continue
        v = rng.choice([i for i in P if i not in b])
        p = [None]*23
        for i,j in zip(s,b):
            p[i]=j
        p[o]=v
        target = {key:i for i,key in signatures(B,v).items()}
        translated = {m:move(m,p) for key in src.values() for m in key}
        for i,key in src.items():
            dest=target.get(tuple(sorted(translated[m] for m in key)))
            if dest is None:
                break
            p[i]=dest
        else:
            if (not fix0 or p[0]==0) and preserves(p):
                return bytes(p)

gens=[]
while not gens or int(PermutationGroup([Permutation(list(g)) for g in gens]).order()) != 443520:
    gens.append(random_M23(True))
print("M22 generators", [g.hex() for g in gens], flush=True)

def table(p):
    return bytes.maketrans(I,p)
def inv(p):
    return bytes(p.index(i) for i in P)
def cycles(p):
    rem=set(P)
    out=[]
    while rem:
        u=min(rem)
        cyc=[]
        while u in rem:
            rem.remove(u)
            cyc.append(u)
            u=p[u]
        out.append(cyc)
    return out
tabs=[table(p) for p in gens]
group={I}
todo=[I]
while todo:
    u=todo.pop()
    for t in tabs:
        v=u.translate(t)
        if v not in group:
            group.add(v)
            todo.append(v)
assert len(group)==443520
conj=[(inv(p),table(p)) for p in gens]
hexads=[h^1 for h in heps if h&1]
assert len(hexads)==77
rows=[]
while group:
    rep=group.pop()
    todo=[rep]
    size=0
    while todo:
        u=todo.pop()
        size+=1
        for q,t in conj:
            v=bytes(u[i] for i in q).translate(t)
            if v in group:
                group.remove(v)
                todo.append(v)
    fp=sum(i==j for i,j in enumerate(rep))
    # HS graph based at infinity: 1 vertex, 22 points, 77 hexads.
    fix_hs=1+(fp-1)+sum(move(h,rep)==h for h in hexads)
    rows.append((rep,size,fp,fix_hs))
assert sum(r[1] for r in rows)==443520
for rep,size,fp,fx in sorted(rows,key=lambda r:(r[1],r[0])):
    print("M22",rep.hex(),"size",size,"fix23",fp,"fixHS",fx)

# For any transitive coset action, the nonderangement proportion is
# E_{h in H}[1/fix(h)]. Also, in M23 the mass of a class with fixed
# points can be recovered from M22, weighting by 1/fix23.
weights=[(h,F(size,443520*fp)) for h,size,fp,_ in rows]
def cyclic_normalizer(h):
    cs=cycles(h)
    assert len({len(c) for c in cs})==len(cs)
    k=lcm(*(len(c) for c in cs))
    count=0
    for e in range(1,k):
        if gcd(e,k)!=1:
            continue
        for shifts in product(*(range(len(c)) for c in cs)):
            g=list(P)
            for c,t in zip(cs,shifts):
                for i,x in enumerate(c):
                    g[x]=c[(t+e*i)%len(c)]
            count+=preserves(g)
    return k,count
found={}
for _ in range(3000):
    if len(found)==3:
        break
    h=random_M23()
    if any(h[i]==i for i in P):
        continue
    cs=cycles(h)
    k=lcm(*(len(c) for c in cs))
    if k not in found:
        assert k in (14,15,23)
        _,normal=cyclic_normalizer(h)
        mass=F(sum(gcd(j,k)==1 for j in range(k)),normal)
        weights.append((h,mass))
        found[k]=h
        print("M23 fixed-point-free rational class",k,h.hex(),
              "normalizer",normal,"mass",mass)
assert len(found)==3 and sum(w for _,w in weights)==1
def result(label,order,delta):
    D=delta*order
    assert D.denominator==1
    print(label,"|G|",order,"D",D,"delta",delta,"margin",325*D-89*order)
result("M24/M23",244823040,
       1-sum(w/(1+sum(h[i]==i for i in P)) for h,w in weights))
result("HS/M22",44352000,
       1-sum(F(size,443520*fx) for _,size,_,fx in rows))
```
