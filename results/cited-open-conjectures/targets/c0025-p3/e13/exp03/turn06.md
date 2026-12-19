```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache

A = ((2,-1,0,0),(-1,2,-2,0),(0,-1,2,-1),(0,0,-1,2))
simple = [tuple(int(i == j) for j in range(4)) for i in range(4)]
def ref(r,i):
    a = list(r)
    a[i] -= sum(r[j]*A[j][i] for j in range(4))
    return tuple(a)

dual = dict(zip(simple,simple[::-1]))
long = dict(zip(simple,(True,True,False,False)))
rr = simple[:]
for r in rr:
    for i in range(4):
        t = ref(r,i)
        if t not in dual:
            dual[t],long[t] = ref(dual[r],3-i),long[r]
            rr.append(t)
R = sorted((r for r in rr if min(r) >= 0),key=lambda r:(sum(r),r))
ix = {r:i for i,r in enumerate(R)}
n = len(R)
bits = [1<<i for i in range(n)]
si = [ix[r] for r in simple]
sigma = [ix[dual[r]] for r in R]
corr = [[0]*n for _ in R]
nc = [0]*n
for i,r in enumerate(R):
    for j in range(i+1,n):
        s = R[j]
        t = tuple(a+b for a,b in zip(r,s))
        if t not in ix or (not long[r] and not long[s] and long[t]):
            continue
        v = bits[ix[t]]
        if long[r] != long[s]:
            h = s if long[r] else r
            v |= bits[ix[tuple(a+b for a,b in zip(t,h))]]
        corr[i][j],nc[i] = v,nc[i]|bits[j]

@lru_cache(maxsize=100000)
def insert(x,i):
    b = bits[i]
    tail = x & -(2*b)
    if not tail & nc[i]:
        return x ^ b
    return ((x ^ b) & (2*b-1)) | twist(i,tail)

@lru_cache(maxsize=100000)
def twist(i,t):
    v = t & nc[i]
    if not v:
        return t
    b = v & -v
    pre = t & (2*b-1)
    return pre | mul(corr[i][b.bit_length()-1],twist(i,t ^ pre))

def mul(x,y):
    while y:
        b = y & -y
        x = insert(x,b.bit_length()-1)
        y ^= b
    return x

@lru_cache(maxsize=100000)
def inv(x):
    y = 0
    while x:
        i = x.bit_length()-1
        y = insert(y,i)
        x ^= bits[i]
    return y

def conj(x,g):
    return mul(inv(g),mul(x,g))

def perm(x,p):
    y = 0
    while x:
        b = x & -x
        j = p[b.bit_length()-1]
        assert j >= 0
        y = insert(y,j)
        x ^= b
    return y

level = {0:tuple(bits)}
pivots = []
for i,b in enumerate(bits):
    nxt,piv = {},{}
    for x,gens in level.items():
        switches = [bool(conj(x,g)&b) for g in gens]
        if any(switches):
            j = max(k for k,v in enumerate(switches) if v)
            h = gens[j]
            piv[x] = h
            nxt[x] = tuple(mul(g,h) if switches[k] else g
                           for k,g in enumerate(gens) if k != j)
        else:
            nxt[x] = nxt[x|b] = gens
    level = nxt
    pivots.append(piv)

@lru_cache(maxsize=100000)
def ambient_U_label(x):
    for b,piv in zip(bits,pivots):
        if x & b and (h := piv.get(x & (b-1))) is not None:
            x = conj(x,h)
    assert x in level
    return x

fixed,gensH = [0],[]
for i,j in enumerate(sigma):
    if i < j:
        a = mul(bits[i],bits[j])
        if perm(a,sigma) != a:
            a = mul(a,bits[ix[tuple(v+w for v,w in zip(R[i],R[j]))]])
        assert perm(a,sigma) == a
        gensH.append(a)
        fixed += [mul(x,a) for x in fixed]
assert len(set(fixed)) == 4096
H_label,H_cU = {},{}
for x in sorted(fixed):
    if x in H_label:
        continue
    orbit = [x]
    H_label[x] = x
    for y in orbit:
        for a in gensH:
            z = conj(y,a)
            if z not in H_label:
                H_label[z] = x
                orbit.append(z)
    H_cU[x] = 4096//len(orbit)
assert H_label.keys() == set(fixed)

def build_classes(words,panels,centralizers,label,weyl_order):
    # The simple Ree reflections lift to the longest words in the two
    # graph-stable standard parabolics. A panel neighbor is a*n_w*B.
    def image(r,word):
        for i in word:
            r = ref(r,i)
        return r
    posmaps = [[ix.get(image(r,word),-1) for r in R] for word in words]
    weylgens = [[rr.index(image(r,word)) for r in rr] for word in words]
    e = tuple(range(48))
    W,seen,parents = [e],{e},[]
    for k,w in enumerate(W):
        for j,p in enumerate(weylgens):
            z = tuple(p[i] for i in w)
            if z not in seen:
                W.append(z); seen.add(z); parents.append((k,j))
    assert len(W) == weyl_order
    trans = {}
    for x in centralizers:
        for j,(p,panel) in enumerate(zip(posmaps,panels)):
            neg = sum(bits[i] for i,k in enumerate(p) if k < 0)
            trans[x,j] = (() if x & neg else
                          tuple(label(perm(conj(x,a),p)) for a in panel))
    assert all(x in trans[y,j] for (x,j),ys in trans.items() for y in ys)
    rep,c = {},{}
    for x in sorted(centralizers):
        if x in rep:
            continue
        component = [x]
        rep[x] = x
        for y in component:
            for j in range(len(words)):
                for z in trans[y,j]:
                    if z not in rep:
                        rep[z] = x
                        component.append(z)
        paths,returns = [{x:1}],1
        for k,j in parents:
            dest = Counter()
            for y,m in paths[k].items():
                for z in trans[y,j]:
                    dest[z] += m
            paths.append(dest)
            returns += dest[x]
        c[x] = returns*centralizers[x]
    return rep,c

gclass,cG = build_classes([(i,) for i in range(4)],[(0,bits[i]) for i in si],
                          {x:1<<len(v) for x,v in level.items()},ambient_U_label,1152)
words = [(0,3),(1,2,1,2)]
panels = []
for word in words:
    levi = sum(bits[i] for i,r in enumerate(R)
               if all(r[j] == 0 for j in set(range(4))-set(word)))
    panels.append([a for a in fixed if not a & ~levi])
assert list(map(len,panels)) == [2,4]
hclass,cH = build_classes(words,panels,H_cU,H_label.__getitem__,16)
G,H = 3311126603366400,35942400
assert sum(Fraction(G,c) for c in cG.values()) == 2**48
assert sum(Fraction(H,c) for c in cH.values()) == 2**24
hweight = defaultdict(Fraction)
for x,c in cH.items():
    hweight[gclass[ambient_U_label(x)]] += Fraction(1,c)

# Nonzero entries of the coset permutation character:
# fix(x) = |C_G(x)| * sum_{h^H inside x^G} 1/|C_H(h)|.
rows = []
for x,v in sorted(hweight.items()):
    o,y = 1,x
    while y:
        y = mul(y,y)
        o *= 2
    f = cG[x]*v
    assert f.denominator == 1
    rows.append((o,cG[x],int(f)))
print("Ree unipotent classes:",len(cH),"fusion image:",len(rows))
print("unipotent (mask,order,ambient centralizer,fixed cosets):",
      [(x,*row) for x,row in zip(sorted(hweight),rows)])

# For Ree semisimple parts 3, 5, 13 the centralizers have orders
# 216, 100, 13. The SU3(2) unipotent class sizes are 1,9,18,18,18;
# in C5 x (5:4), the two order-four classes fuse in the ambient group.
for o,c,v,ch in [(3,46656,1,216),(6,576,9,216)]+[(12,48,18,216)]*3+[
        (5,3600,1,100),(10,80,5,100),(20,40,10,100),(13,13,1,13)]:
    assert c*v%ch == 0
    rows.append((o,c,c*v//ch))
assert all(G%c == 0 for _,c,_ in rows)
assert sum(Fraction(f,c) for _,c,f in rows) == 1
rank = sum(Fraction(f*f,c) for _,c,f in rows)
assert rank.denominator == 1
print("complete nonzero (order,centralizer,fixed cosets):multiplicity",
      sorted(Counter(rows).items()))
print("degree,rank:",G//H,rank)
D = G-sum(G//c for _,c,_ in rows)
print("D, delta, 325D-89|G|:",D,Fraction(D,G),325*D-89*G)
```
