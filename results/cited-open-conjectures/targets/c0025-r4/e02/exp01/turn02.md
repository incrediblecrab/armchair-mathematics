```python
from pathlib import Path
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import prod
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

G, H, n = 3311126603366400, 47377612800, 69888
path = Path("f4b4-5520boo_/action.npz")
with np.load(path, allow_pickle=False) as data:
    omega = data["omega"]
    trans = data["trans"].tolist()
assert len(omega) == n and len(trans) == 256
E = [1 << i for i in range(8)]
I26 = [1 << i for i in range(26)]

def image(m, x):
    y = 0
    while x:
        b = x & -x
        y ^= m[b.bit_length()-1]
        x ^= b
    return y

def pairing(x, y):
    return ((x & (((y & 15) << 4) | (y >> 4))).bit_count() & 1)

def fixed_cosets(m):
    # Reduce the natural matrix to identity, retaining its transvection word.
    a = list(m)
    fixed, word = [], []
    for j in (0,4,1,5,2,6,3,7):
        x, y = a[j], E[j]
        if x != y:
            if pairing(x,y):
                steps = [x ^ y]
            else:
                z = next(z for z in range(1,256)
                         if pairing(x,z) and pairing(y,z) and
                         all(not pairing(x ^ z,t) for t in fixed))
                steps = [x ^ z, z ^ y]
            for t in steps:
                word.append(t)
                a = [v ^ (t if pairing(v,t) else 0) for v in a]
        fixed.append(y)
    assert a == E
    # This product is the inverse of the lift; it fixes the same points.
    cols = I26[:]
    for t in word:
        cols = [image(trans[t],v) for v in cols]
    out = np.zeros_like(omega)
    for k in range(0,26,8):
        tab = np.zeros(256, dtype=np.uint32)
        for j,c in enumerate(cols[k:k+8]):
            tab[1<<j:2<<j] = tab[:1<<j] ^ c
        out ^= tab[(omega >> k) & 255]
    f = int(np.count_nonzero(out == omega))
    assert f >= 1
    return f

def pmul(a,b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        b >>= 1
    return c

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def ppow(p,s):
    v = 1
    for _ in range(s):
        v = pmul(v,p)
    return v

def recip(p):
    return int(bin(p)[2:][::-1],2)

irred = []
for p in range(3,512,2):
    if all(rem(p,q) for q in irred if 2*(q.bit_length()-1) <= p.bit_length()-1):
        irred.append(p)
blocks = [(p,s) for p in irred for s in range(1,1+8//(p.bit_length()-1))]
def types(left=8, start=0, prefix=()):
    if not left:
        t = Counter(prefix)
        if all(t[recip(p),s] == m and not (p==3 and s%2 and m%2)
               for (p,s),m in t.items()):
            yield prefix
        return
    for j in range(start,len(blocks)):
        p,s = blocks[j]
        k = s*(p.bit_length()-1)
        if k <= left:
            yield from types(left-k,j,prefix+((p,s),))

def cyclic_cols(u, modulus, count):
    for _ in range(count):
        yield u
        u = rem(u << 1,modulus)

slots = list(combinations(range(8),2))
def wedge(x,y):
    return sum(1 << k for k,(i,j) in enumerate(slots)
               if ((x>>i & y>>j) ^ (x>>j & y>>i)) & 1)

def nullbasis(eqs):
    piv = {}
    for v in eqs:
        while v:
            j = v.bit_length()-1
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
    free = [j for j in range(28) if j not in piv]
    basis = []
    for j in free:
        v = 1 << j
        for k,r in sorted(piv.items()):
            if (r & v).bit_count() & 1:
                v |= 1 << k
        basis.append(v)
    return free,basis

def gl_centralizer(typ):
    c = 1
    for p in set(p for p,s in typ):
        d = p.bit_length()-1
        lens = [s for q,s in typ if p==q]
        power = d * sum(sum(s>=i for s in lens)**2 for i in range(1,max(lens)+1))
        for mult in Counter(lens).values():
            for j in range(1,mult+1):
                power -= d*j
                c *= (1 << (d*j))-1
        c <<= power
    return c

def centralizer_generators(info):
    # Units on each cyclic summand and elementary additions between summands.
    for p,s,k,i,mod in info:
        for u in range(2,1 << k):
            if rem(u,p):
                g = E[:]
                g[i:i+k] = [v << i for v in cyclic_cols(u,mod,k)]
                yield g
        for q,t,l,j,dmod in info:
            if p != q or j == i:
                continue
            base = ppow(p,max(0,t-s))
            for z in range((p.bit_length()-1)*min(t,s)):
                g = E[:]
                for h,v in enumerate(cyclic_cols(base << z,dmod,k)):
                    g[i+h] ^= v << j
                yield g

def form_orbits(info,free,basis):
    # All invariant alternating forms, including singular ones at this stage.
    k = len(free)
    N = 1 << k
    labels = np.arange(N,dtype=np.int32)
    cnt = N
    seen = {tuple(1 << i for i in range(k))}
    for g in centralizer_generators(info):
        ws = [wedge(g[i],g[j]) for i,j in (slots[b] for b in free)]
        act = tuple(sum(((v & w).bit_count() & 1) << j for j,w in enumerate(ws))
                    for v in basis)
        if act in seen:
            continue
        seen.add(act)
        perm = np.zeros(N,dtype=np.int32)
        for j,v in enumerate(act):
            perm[1<<j:2<<j] = perm[:1<<j] ^ v
        dest = labels[perm]
        dif = labels != dest
        if np.any(dif):
            graph = coo_matrix((np.ones(int(dif.sum()),dtype=bool),
                                (labels[dif],dest[dif])),shape=(cnt,cnt))
            cnt,merge = connected_components(graph,directed=False)
            labels = merge[labels]
    _,first,counts = np.unique(labels,return_index=True,return_counts=True)
    for code,count in zip(first,counts):
        yield image(basis,int(code)),int(count)

def symplectic_coordinates(form, m):
    rows = [0]*8
    for k,(i,j) in enumerate(slots):
        if form >> k & 1:
            rows[i] |= E[j]
            rows[j] |= E[i]
    def B(x,y):
        return (image(rows,x) & y).bit_count() & 1
    todo,es,fs = E[:],[],[]
    while todo:
        x = todo.pop(0)
        j = next((i for i,y in enumerate(todo) if B(x,y)),None)
        if j is None:
            return None
        y = todo.pop(j)
        es.append(x)
        fs.append(y)
        todo = [z ^ (x if B(z,y) else 0) ^ (y if B(z,x) else 0) for z in todo]
    a = [sum(B(image(m,z),w) << j for j,w in enumerate(fs+es)) for z in es+fs]
    assert all(pairing(a[i],a[j]) == pairing(E[i],E[j]) for i,j in slots)
    return a

# One Sp-class per orbit of the GL-centralizer on nonsingular invariant
# alternating forms. Its Sp-centralizer has order |C_GL| / orbit length.
rows = []
for typ in types():
    if typ == ((3,1),)*8:
        rows.append((typ,0,H,n,E[:]))
        continue
    if Counter(typ) == Counter({(3,1):6,(3,2):1}):
        m = [x ^ (1 if pairing(1,x) else 0) for x in E]
        rows.append((typ,0,H//255,fixed_cosets(m),m))
        continue
    info,m = [],[]
    for p,s in typ:
        k,i,mod = (p.bit_length()-1)*s,len(m),ppow(p,s)
        info.append((p,s,k,i,mod))
        m.extend(v << i for v in cyclic_cols(2,mod,k))
    free,basis = nullbasis([wedge(m[i],m[j]) ^ (1 << l)
                            for l,(i,j) in enumerate(slots)])
    cgl = gl_centralizer(typ)
    for form,length in form_orbits(info,free,basis):
        a = symplectic_coordinates(form,m)
        if a is None:
            continue
        assert cgl % length == 0
        c = cgl//length
        assert H % c == 0
        rows.append((typ,form,c,fixed_cosets(a),a))

hist = Counter()
for typ,form,c,f,a in rows:
    hist[f] += H//c
assert sum(hist.values()) == H
covered = sum(Fraction(n*mass,f) for f,mass in hist.items())
assert covered.denominator == 1
D = G-int(covered)
print("Sp8 classes, total H mass, identity fixed points:",len(rows),sum(hist.values()),hist[n])
print("(fixed cosets, number of subgroup elements):",sorted(hist.items()))
print("D, delta, signed comparison:",D,Fraction(D,G),325*D-89*G)
print("Sp8 certificate (natural matrix columns, centralizer, fixed cosets):")
for _,_,c,f,a in rows:
    print(bytes(a).hex(),c,f)
```
