```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm
from pathlib import Path
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

# Coordinate 23 is infinity. Construct the extended binary Golay code.
I = bytes(range(24))
def cycles_perm(*cs):
    p = bytearray(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return bytes(p)

a = cycles_perm(list(range(23)))
b = cycles_perm(*[[i-1 for i in c] for c in
    [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]])
def perm_mask(x,p):
    return sum(1 << p[i] for i in range(24) if x >> i & 1)

for exponents in ([0,1,5,6,7,9,11],[0,2,4,5,6,10,11]):
    f = sum(1 << i for i in exponents)
    code = [0]
    for j in range(12):
        row = f << j
        row |= (row.bit_count() & 1) << 23
        code += [x ^ row for x in code]
    C = set(code)
    if all(perm_mask(x,b) in C for x in code):
        break
else:
    raise ValueError("M23 generator did not preserve either Golay code")
assert len(C)==4096 and sum(x.bit_count()==8 for x in C)==759
P = lambda p: Permutation(list(p),size=24)
M23 = PermutationGroup(P(a),P(b))
M22 = M23.stabilizer(0)
assert M23.order()==10200960 and M22.order()==443520
print("Golay polynomial exponents:",exponents,flush=True)

def cycles(h):
    left = set(I)
    cs = []
    while left:
        a = min(left)
        c = []
        while a in left:
            left.remove(a)
            c.append(a)
            a = h[a]
        cs.append(c)
    return sorted(cs,key=lambda c:(-len(c),c))

def tab(p):
    return bytes.maketrans(I,p)
def power(p,k):
    t = tab(p)
    r = I
    for _ in range(k):
        r = r.translate(t)
    return r
def shape(h):
    return tuple(map(len,cycles(h)))

def rational_reps(H):
    rng = Random(12409)
    gs = [tab(bytes(s.array_form)) for s in H.generators]
    x = I
    reps = {shape(x):x}
    processed = set()
    for _ in range(16000):
        x = x.translate(rng.choice(gs))
        typ = shape(x)
        if typ not in processed:
            processed.add(typ)
            n = lcm(*typ)
            for k in range(1,n+1):
                y = power(x,k)
                reps.setdefault(shape(y),y)
    return reps

def rational_size(H,h):
    cs = cycles(h)
    n = lcm(*map(len,cs))
    if n==1:
        return 1
    length = {i:len(c) for c in cs for i in c}
    domain = [i for c in cs for i in c if i not in (23,) and
              any(g(i)!=i for g in H.generators)]
    base,sg = H.schreier_sims_incremental(base=domain)
    chain = []
    assigned = set()
    for v in base:
        sg = [g for g in sg if not g.is_Identity]
        if not sg:
            break
        trans = [tab(bytes(t.array_form)) for t in
                 PermutationGroup(sg).orbit_transversal(v)]
        pred = next((w for w in assigned if h[w]==v),None)
        chain.append((v,pred,trans))
        assigned.add(v)
        sg = [g for g in sg if g(v)==v]
    def transport(k,all_solutions):
        hk = power(h,k)
        def walk(j,p):
            if j==len(chain):
                return int(all(p[h[i]]==hk[p[i]] for i in I))
            v,pred,trans = chain[j]
            target = hk[p[pred]] if pred is not None else -1
            total = 0
            for t in trans:
                w = p[t[v]]
                if length[w]!=length[v] or (target!=-1 and w!=target):
                    continue
                q = t[:24].translate(tab(p))
                total += walk(j+1,q)
                if total and not all_solutions:
                    return 1
            return total
        return walk(0,I)
    units = [k for k in range(1,n) if gcd(k,n)==1]
    centralizer = transport(1,True)
    conjugate_powers = 1+sum(transport(k,False) for k in units if k!=1)
    num,rem = divmod(int(H.order())*len(units),centralizer*conjugate_powers)
    assert not rem
    return num

# A Leech vector is given in integer coordinates divided by sqrt(8).
# Its entries have parity m; {i : x_i != m mod 4} is a Golay word,
# and sum x_i = 4m mod 8. Fixed vectors are constant on each cycle.
@lru_cache(None)
def ways(parts,energy,total):
    if energy<0 or total*total>energy*sum(t for t,r in parts):
        return 0
    if not parts:
        return int(energy==total==0)
    t,r = parts[0]
    return sum(ways(parts[1:],energy-t*y*y,total-t*y)
               for y in range(-6,7) if y%4==r and t*y*y<=energy)

def leech_fix(h,energy,sign,oriented_pair=False):
    # sign=+1: v=(5 at infinity,1 elsewhere); sign=-1: (-3,1,...,1).
    # Require (v,w)=1. For McL also require (x,w)=-1,
    # where x=(4 at infinity,4 at 0,0 elsewhere).
    cs = cycles(h)
    masks = [(sum(1<<i for i in c),len(c)) for c in cs
             if 23 not in c and not(oriented_pair and 0 in c)]
    mult = Counter()
    for cw in code:
        if any(cw&m not in (0,m) for m,t in masks):
            continue
        key = (cw>>23&1,cw&1 if oriented_pair else -1,
               tuple(sorted((t,int(bool(cw&m))) for m,t in masks)))
        mult[key] += 1
    out = 0
    for (bi,b0,rest),freq in mult.items():
        for m in (0,1):
            parts = tuple(sorted(((t,(m+2*u)%4) for t,u in rest),reverse=True))
            for yi in range(-6,7):
                if yi%4 != (m+2*bi)%4:
                    continue
                total = 8-sign*4*yi
                if total%8 != 4*m%8:
                    continue
                if oriented_pair:
                    y0 = -2-yi
                    if y0%4 != (m+2*b0)%4:
                        continue
                    out += freq*ways(parts,energy-yi*yi-y0*y0,total-yi-y0)
                else:
                    out += freq*ways(parts,energy-yi*yi,total-yi)
    return out

hexads = [x for x in code if x.bit_count()==8 and x&1 and x>>23]
assert len(hexads)==77
def getfix(name,h):
    if name=="M24/M23":
        return sum(h[i]==i for i in I)
    if name=="HS/M22":
        return (1+sum(h[i]==i for i in range(1,23))+
                sum(perm_mask(x,h)==x for x in hexads))
    if name=="Co3/M23":
        return leech_fix(h,32,1)
    if name=="Co2/M23":
        return leech_fix(h,48,-1)
    return leech_fix(h,32,1,True)

for H,actions in [(M22,{"HS/M22":100,"McL/M22":2025}),
                  (M23,{"M24/M23":24,"Co3/M23":48600,"Co2/M23":4147200})]:
    reps = rational_reps(H)
    horder = int(H.order())
    rows = []
    for typ,h in sorted(reps.items(),key=lambda z:(lcm(*z[0]),z[0])):
        count = rational_size(H,h)
        fixed = [getfix(name,h) for name in actions]
        if h==I:
            assert fixed==list(actions.values()), (fixed,actions)
        assert all(fixed)
        rows.append((count,fixed))
        print("H",horder,"cycle type",dict(sorted(Counter(typ).items())),
              "rational class size",count,"fixed",fixed,flush=True)
    assert sum(c for c,fx in rows)==horder, "rational classes incomplete"
    for j,(name,degree) in enumerate(actions.items()):
        # Count incident (g, fixed point) pairs with weight 1/fix(g).
        delta = 1-sum(Fraction(c,fx[j]) for c,fx in rows)/horder
        order = horder*degree
        D = delta*order
        assert D.denominator==1
        print("EXACT",name,"degree",degree,"order",order,"D",D,
              "delta",delta,"325D-89|G|",325*D-89*order,flush=True)
    ways.cache_clear()

for glob in ("/var/cache/apt/archives/*ctbl*","/usr/share/gap*",
             "/opt/conda/pkgs/*ctbl*","/usr/share/sagemath*",
             "/usr/local/share/julia/artifacts/*/share/gap/pkg/ctbl*"):
    import glob as gl
    print(glob,gl.glob(glob))
```
