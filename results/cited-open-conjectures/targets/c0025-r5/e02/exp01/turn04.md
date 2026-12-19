```python
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
import numpy as np

action = np.load("f4b4_action.npz")
omega = action["omega"]
lift = [tuple(map(int, row)) for row in action["lift"]]
types = json.loads(Path("sp8_gl_types.json").read_text())
G, H = 3311126603366400, 47377612800
assert G == H * len(omega)
rng = Random(69888)
pairs = list(combinations(range(8), 2))
unit = tuple(1 << i for i in range(8))

def lin(cols, v):
    ans = 0
    while v:
        a = v & -v
        ans ^= cols[a.bit_length()-1]
        v -= a
    return ans

def table(cols):
    t = [0]
    for v in cols:
        t += [a ^ v for a in t]
    return t

def act(cols, arr):
    z = np.zeros_like(arr)
    for i in range(0, len(cols), 8):
        tab = np.array(table(cols[i:i+8]), dtype=np.uint32)
        z ^= tab[(arr >> i) & (len(tab)-1)]
    return z

def mul(a,b):
    return tuple(lin(a,x) for x in b)

def rank(cols):
    piv = {}
    for v in cols:
        while v:
            i = v.bit_length()
            if i not in piv:
                piv[i] = v
                break
            v ^= piv[i]
    return len(piv)

def symp(v,w):
    return ((((v >> 4) | ((v & 15) << 4)) & w).bit_count() & 1)

def gram(form):
    a = [0]*8
    for i,(j,k) in enumerate(pairs):
        if form >> i & 1:
            a[j] |= 1 << k
            a[k] |= 1 << j
    return a

def normalized(m, form):
    a = gram(form)
    def b(x,y):
        return (lin(a,x) & y).bit_count() & 1
    space = list(unit)
    e,f = [],[]
    while space:
        u = space.pop(0)
        v = space.pop(next(i for i,z in enumerate(space) if b(u,z)))
        e.append(u)
        f.append(v)
        space = [z ^ (v if b(z,u) else 0) ^ (u if b(z,v) else 0) for z in space]
    base = e+f
    inv = {z:i for i,z in enumerate(table(base))}
    return tuple(inv[lin(m,v)] for v in base)

def fixed_cosets(m):
    # Left-reduce m to I by symplectic transvections. The inverse word
    # lifts to the Chevalley module and acts on the actual 69,888 points.
    cur = list(m)
    done, word = [],[]
    for i in (0,4,1,5,2,6,3,7):
        a,b = cur[i],unit[i]
        if a != b:
            if symp(a,b):
                step = [a^b]
            else:
                c = next(c for c in range(1,256) if symp(a,c) and symp(b,c)
                         and all(symp(a^c,z)==0 for z in done))
                step = [a^c, c^b]
            for v in step:
                cur = [x ^ (v if symp(x,v) else 0) for x in cur]
            word += step
        done.append(b)
        assert cur[i] == b
    assert tuple(cur)==unit
    big = tuple(1<<j for j in range(26))
    for v in word:
        big = mul(big,lift[v])
    assert tuple(x&255 for x in big[:8])==m
    return int(np.count_nonzero(act(big,omega)==omega))

def pull(a, bas):
    gr = gram(bas)
    z = mul(gr,a)
    return sum(((z[i]&a[j]).bit_count()&1)<<k for k,(i,j) in enumerate(pairs))

def centralizer_actions(typ,m,ker):
    # Sampling ONLY selects orbit generators. Even the trivial subgroup
    # works: every invariant form is accounted for below with its exact weight.
    blocks = []
    for p,ls in typ:
        for k in ls:
            d = (p.bit_length()-1)*k
            poly = 1
            for _ in range(k):
                poly = npoly = lin([p<<j for j in range(poly.bit_length())],poly)
            chains = []
            for v in range(256):
                chain = [v]
                for j in range(d):
                    chain.append(lin(m,chain[-1]))
                if lin(chain,poly)==0:
                    chains.append(chain[:-1])
            blocks.append(chains)
    free = [(x&-x).bit_length()-1 for x in ker]
    assert all(((a>>j)&1)==(i==k) for i,a in enumerate(ker) for k,j in enumerate(free))
    transforms = set()
    for _ in range(12):
        while True:
            a = tuple(y for block in blocks for y in rng.choice(block))
            if rank(a)==8:
                break
        assert mul(m,a)==mul(a,m)
        cols = []
        for v in ker:
            w = pull(a,v)
            coord = sum(((w>>j)&1)<<i for i,j in enumerate(free))
            assert lin(ker,coord)==w
            cols.append(coord)
        transforms.add(tuple(cols))
    return list(transforms)

def orbit_sizes(ker, transforms):
    n = 1<<len(ker)
    if n <= 2048:
        maps = [table(a) for a in transforms]
        seen = set()
        for v in range(n):
            if v not in seen:
                orbit, todo = {v}, [v]
                while todo:
                    x = todo.pop()
                    for a in maps:
                        y = a[x]
                        if y not in orbit:
                            orbit.add(y)
                            todo.append(y)
                seen.update(orbit)
                yield lin(ker,v),len(orbit)
    else:
        allv = np.arange(n,dtype=np.uint32)
        maps = [act(a,allv) for a in transforms]
        seen = np.zeros(n,dtype=bool)
        for v in range(n):
            if seen[v]: continue
            front = np.array([v],dtype=np.uint32)
            seen[v] = True
            size = 1
            while len(front):
                new = np.unique(np.concatenate([a[front] for a in maps]))
                front = new[~seen[new]]
                seen[front] = True
                size += len(front)
            yield lin(ker,v),size

hist = Counter()
for typ,m,ker,nd,cgl in types:
    local = Counter()
    r = rank([x^y for x,y in zip(m,unit)])
    if r==0:
        local[len(omega)] = nd
    elif r==1:
        assert H*nd == 255*cgl
        local[fixed_cosets(tuple(v^(8 if symp(v,8) else 0) for v in unit))] = nd
    else:
        for form, size in orbit_sizes(ker,centralizer_actions(typ,m,ker)):
            if rank(gram(form))==8:
                local[fixed_cosets(normalized(m,form))] += size
    assert sum(local.values())==nd, (typ,local,nd)
    for f,n in local.items():
        # A GL class with cgl-element centralizer contributes H*n/cgl
        # elements of Sp8 when n invariant nonsingular forms give this f.
        assert f>0 and (H*n)%cgl==0
        hist[f] += H*n//cgl

assert sum(hist.values())==H
# Every nonderangement with f fixed points occurs at f point stabilizers.
hit_probability = sum(Fraction(n,H*f) for f,n in hist.items())
delta = 1-hit_probability
D = G*delta
assert D.denominator==1
print("Sp8 histogram (number of fixed cosets, number of elements):",sorted(hist.items()))
print("D =",D,"delta =",delta,"325D-89|G| =",325*D-89*G)
print("parent nonderangements =",G-D,"sum over parent fixed-point incidences =",len(omega)*H)
```
