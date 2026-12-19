```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod

# Positive-root coordinates for U in F4(2); the first two simple roots are long.
A = ((2,-1,0,0),(-1,2,-2,0),(0,-1,2,-1),(0,0,-1,2))
simple = [tuple(int(i == j) for j in range(4)) for i in range(4)]
def reflect(r,i):
    a = list(r)
    a[i] -= sum(r[j]*A[j][i] for j in range(4))
    return tuple(a)

dual = dict(zip(simple,simple[::-1]))
long = dict(zip(simple,(True,True,False,False)))
queue = simple[:]
for r in queue:
    for i in range(4):
        t = reflect(r,i)
        v = reflect(dual[r],3-i)
        if t not in dual:
            dual[t],long[t] = v,long[r]
            queue.append(t)
        assert dual[t] == v
R = sorted((r for r in queue if min(r) >= 0),key=lambda r:(sum(r),r))
assert len(R) == 24
idx = {r:i for i,r in enumerate(R)}
n = len(R)
bits = [1<<i for i in range(n)]
si = [idx[r] for r in simple]
sigma = [idx[dual[r]] for r in R]
sr = [[idx.get(reflect(r,i),-1) for r in R] for i in range(4)]

# In characteristic two, the nontrivial rank-two commutator factors
# commute with both inputs. Store their ordered positive-root coordinates.
corr = [[0]*n for _ in R]
noncomm = [0]*n
for i,r in enumerate(R):
    for j in range(i+1,n):
        s = R[j]
        t = tuple(a+b for a,b in zip(r,s))
        if t not in idx or (not long[r] and not long[s] and long[t]):
            continue
        v = bits[idx[t]]
        if long[r] != long[s]:
            h = s if long[r] else r
            z = tuple(a+b for a,b in zip(t,h))
            v |= bits[idx[z]]
        assert (v & ((bits[j]<<1)-1)) == 0
        corr[i][j] = v
        noncomm[i] |= bits[j]

@lru_cache(maxsize=100000)
def insert(x,i):
    b = bits[i]
    tail = x & -(2*b)
    if not tail & noncomm[i]:
        return x ^ b
    return ((x ^ b) & (2*b-1)) | twist_tail(i,tail)

@lru_cache(maxsize=100000)
def twist_tail(i,t):
    v = t & noncomm[i]
    if not v:
        return t
    b = v & -v
    prefix = t & (2*b-1)
    return prefix | mul(corr[i][b.bit_length()-1],twist_tail(i,t ^ prefix))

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

# Construct the whole fixed Sylow subgroup, not just elements whose
# U-conjugacy classes are stable under the graph automorphism.
fixed = [0]
for i,j in enumerate(sigma):
    if i >= j:
        continue
    a = mul(bits[i],bits[j])
    if perm(a,sigma) != a:
        t = tuple(v+w for v,w in zip(R[i],R[j]))
        a = mul(a,bits[idx[t]])
    assert perm(a,sigma) == a
    fixed += [mul(x,a) for x in fixed]
assert len(set(fixed)) == 4096 and all(perm(x,sigma) == x for x in fixed)

# Canonicalize U-conjugacy along the central series of root-coordinate
# prefixes. An index-two stabilizer is obtained by eliminating the last
# nonzero pivot in its triangular polycyclic generating sequence.
level = {0:tuple(bits)}
pivots = []
for i in range(n):
    nxt,piv = {},{}
    b = bits[i]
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
assert sum(1<<(n-len(gens)) for gens in level.values()) == 1<<n

@lru_cache(maxsize=100000)
def canonical(x):
    for i,piv in enumerate(pivots):
        b = bits[i]
        if x & b:
            h = piv.get(x & (b-1))
            if h is not None:
                x = conj(x,h)
    assert x in level
    return x

ree_labels = {canonical(x) for x in fixed}
# A fixed chamber has two other chambers on its i-panel. They are
# both fixed iff the simple-root coordinate is zero, else neither is.
trans = {}
for x in level:
    for i,j in enumerate(si):
        if x & bits[j]:
            trans[x,i] = ()
        else:
            trans[x,i] = tuple(canonical(perm(y,sr[i]))
                               for y in (x,conj(x,bits[j])))
for (x,i),ys in trans.items():
    assert all(x in trans[y,i] for y in ys)

# One reduced gallery type to each Weyl element. Its fixed endpoints
# correspond bijectively to galleries all of whose chambers are fixed.
roots = sorted(dual)
rr = [[roots.index(reflect(r,i)) for r in roots] for i in range(4)]
e = tuple(range(48))
weyl,seen,parents = [e],{e},[]
for k,w in enumerate(weyl):
    for i,p in enumerate(rr):
        z = tuple(p[j] for j in w)
        if z not in seen:
            weyl.append(z); seen.add(z); parents.append((k,i))
assert len(weyl) == 1152

G = 2**24 * prod(2**i-1 for i in (2,6,8,12))
remaining = set(level)
rows = []
while remaining:
    x = min(remaining)
    comp = [x]
    remaining.remove(x)
    for y in comp:
        for i in range(4):
            for z in trans[y,i]:
                if z in remaining:
                    remaining.remove(z)
                    comp.append(z)
    paths = [{x:1}]
    returns = 1
    for k,i in parents:
        dest = {}
        for y,m in paths[k].items():
            for z in trans[y,i]:
                dest[z] = dest.get(z,0)+m
        paths.append(dest)
        returns += dest.get(x,0)
    # Chambers with label [x]_U form a single C_G(x)-orbit with
    # stabilizer C_U(x).
    c = returns << len(level[x])
    assert G % c == 0
    o,y = 1,x
    while y:
        o *= 2
        y = mul(y,y)
    rows.append((o,x,c,not ree_labels.isdisjoint(comp)))
assert sum(G//c for _,_,c,_ in rows) == 2**48
print("U classes, G-unipotent classes, Ree hit classes:",
      len(level),len(rows),sum(int(hit) for *_,hit in rows))
print("order, representative root-word mask, ambient centralizer, meets full Ree")
for row in sorted(rows):
    print(*row)
print("exact missed purely unipotent mass:",
      sum(Fraction(1,c) for _,_,c,hit in rows if not hit))
```
