```python
from itertools import product, combinations
from math import comb
from pathlib import Path
import tempfile
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the Ru point stabilizer ^2F4(2) on the Ree octagon. Use the
# 26-dimensional short-root ideal in the F4 adjoint module in characteristic 2.
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
short = {tuple(2*s*(i==j) for i in range(4)) for j in range(4) for s in (-1,1)}
short.update(product((-1,1),repeat=4))
long = {tuple(2*(s*(i==j)+t*(i==k)) for i in range(4))
        for j,k in combinations(range(4),2) for s,t in product((-1,1),repeat=2)}
roots = short|long
basis = sorted(short)
sim = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
I = np.left_shift(np.uint32(1),np.arange(26,dtype=np.uint32))
def simple(i,sign):
    a = sim[i] if sign==1 else neg(sim[i])
    g = I.copy()
    for j,b in enumerate(basis):
        if b==neg(a):
            g[j] ^= I[24+i-2]^I[basis.index(a)]
        elif b!=a:
            p,c = 0,plus(b,neg(a))
            while c in roots:
                p,c = p+1,plus(c,neg(a))
            k,c = 1,plus(b,a)
            while c in roots:
                if comb(p+k,k)%2:
                    assert c in short
                    g[j] ^= I[basis.index(c)]
                k,c = k+1,plus(c,a)
    for j in (2,3):
        q,rem = divmod(2*dot(a,sim[j]),dot(sim[j],sim[j]))
        assert not rem
        if q%2:
            g[24+j-2] ^= I[basis.index(a)]
    return g

def table(g):
    tabs = []
    for k in range(0,26,8):
        t = np.zeros(1,dtype=np.uint32)
        for v in g[k:k+8]:
            t = np.r_[t,t^v]
        tabs.append(t)
    return tabs
def act(t,v):
    return t[0][v&255]^t[1][(v>>8)&255]^t[2][(v>>16)&255]^t[3][v>>24]
def mm(a,b): return act(table(a),b)
def same(a,b): return np.array_equal(a,b)
x = [simple(i,1) for i in range(4)]
n = [mm(a,mm(simple(i,-1),a)) for i,a in enumerate(x)]
assert all(same(mm(a,a),I) for a in x+n)
# Enumerate the B2 positive group together with the exceptional involution.
pair = [(I,I)]
seen = {I.tobytes():I}
for a,aa in pair:
    for j in (1,2):
        b,bb = mm(a,x[j]),mm(aa,x[3-j])
        if b.tobytes() not in seen:
            seen[b.tobytes()] = bb
            pair.append((b,bb))
        else:
            assert same(bb,seen[b.tobytes()])
fixed = [a for a,aa in pair if same(a,aa)]
assert (len(pair),len(fixed))==(16,4)
v = next(a for a in fixed if not same(mm(a,a),I))
n23 = mm(n[1],n[2])
gs = [mm(x[0],x[3]),v,mm(n[0],n[3]),mm(n23,n23)]
tabs = [table(g) for g in gs]
def orbit(start):
    seen = {int(start)}
    layer = np.array([start],dtype=np.uint32)
    while len(layer):
        new = set(map(int,np.unique(np.concatenate([act(t,layer) for t in tabs]))))-seen
        seen.update(new)
        layer = np.fromiter(new,dtype=np.uint32)
        assert len(seen)<=100000
    return np.array(sorted(seen),dtype=np.uint32)
pt = orbit(I[basis.index((2,0,0,0))])
print("Highest short-root orbit:",len(pt),flush=True)
assert len(pt)==1755
pp = np.array([np.searchsorted(pt,act(t,pt)) for t in tabs],dtype=np.int16)
assert all(same(np.sort(p),np.arange(len(pt))) for p in pp)
P = PermutationGroup([Permutation(p.tolist()) for p in pp])
size = int(P.order())
assert size==35942400
print("Verified Ru point stabilizer order",size,flush=True)
work = Path(tempfile.mkdtemp(prefix="ru-cyclic-",dir="."))
np.savez_compressed(work/"ree.npz",pt=pt,pp=pp,gs=gs)
print("Ree coordinates",work,flush=True)
print("Packed matrix columns",[[int(a) for a in g] for g in gs],flush=True)

# The other Ru suborbit is on 2304 cosets of L2(25):2. Construct L2(25)
# by adjoining to a dihedral 26 an order-three element centralizing one
# of its reflections (whose L2(25)-centralizer is dihedral of order 24).
ii = np.arange(len(pt),dtype=np.int16)
def ip(a): return np.argsort(a).astype(np.int16)
def pw(a,k):
    b = ii
    while k:
        if k&1: b=b[a]
        k//=2
        if k: a=a[a]
    return b
exp = 1
for d in (16,3,5,13):
    exp *= d
def po(a):
    m=size
    for p in (2,3,5,13):
        while m%p==0 and same(pw(a,m//p),ii): m//=p
    return m
rng = np.random.default_rng(140025)
letters = list(pp)+[ip(p) for p in pp]
def rand():
    a = ii
    for j in rng.integers(len(letters),size=36):
        a=a[letters[j]]
    return a
invs = [p for p in pp if same(p[p],ii)] + [pp[1][pp[1]]]
for trial in range(4000):
    w = invs[trial%len(invs)]
    g = rand()
    u = ip(g)[invs[rng.integers(len(invs))][g]]
    t = w[u]
    if not same(t,ii) and same(pw(t,13),ii):
        break
else:
    raise RuntimeError("no D26")
print("D26 from involution pair, trial",trial,flush=True)

# Bray elements generate a subgroup of the reflection centralizer. Exact
# closure, not sampling, is used to test the resulting L2(25) generators.
cg=[]
found={ii.tobytes():ii}
def extend(c):
    if c.tobytes() in found: return
    assert same(c[w],w[c])
    cg.append(c)
    queue=list(found.values())
    for y in queue:
        for a in cg:
            z=a[y]
            k=z.tobytes()
            if k not in found:
                found[k]=z
                queue.append(z)
    assert len(found)<=32768
for j in range(90):
    g=rand()
    z=w[ip(g)[w[g]]]
    m=po(z)
    extend(g[pw(z,(m-1)//2)] if m%2 else pw(z,m//2))
print("Constructed reflection centralizer subgroup",len(found),flush=True)
def asgroup(ps): return PermutationGroup([Permutation(p.tolist()) for p in ps])
l2=None
tried=0
for a in found.values():
    if same(a,ii) or not same(a[a[a]],ii): continue
    tried+=1
    # Screen by the element spectrum of PSL2(25), then certify by group order.
    if not all(any(same(pw(y,d),ii) for d in (5,12,13))
               for k in (1,2,3,4,5,6) for y in (a[pw(t,k)],)):
        continue
    sg=asgroup([t,w,a])
    if sg.order()==7800:
        l2=[t,w,a]
        break
print("Order-three candidates tried",tried,"L2 subgroup order",
      int(asgroup(l2).order()) if l2 else None,flush=True)
if l2:
    np.savez_compressed(work/"l2.npz",l2=l2)
```
