```python
from itertools import product, combinations
from math import comb
from pathlib import Path
import tempfile
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
short = {tuple(2*s*(i==j) for i in range(4)) for j in range(4) for s in (-1,1)}
short.update(product((-1,1),repeat=4))
long = {tuple(2*(s*(i==j)+t*(i==k)) for i in range(4))
        for j,k in combinations(range(4),2) for s,t in product((-1,1),repeat=2)}
roots,basis = short|long,sorted(short)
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
same = np.array_equal
x = [simple(i,1) for i in range(4)]
n = [mm(a,mm(simple(i,-1),a)) for i,a in enumerate(x)]
assert all(same(mm(a,a),I) for a in x+n)

# The two simple-root involutions alone do not generate the full B2 radical.
# Supply the two other positive root groups via Weyl conjugation.
u = [x[1],x[2],mm(n[1],mm(x[2],n[1])),mm(n[2],mm(x[1],n[2]))]
pair = [(I,I)]
seen = {I.tobytes():I}
for a,aa in pair:
    for j in range(4):
        b,bb = mm(a,u[j]),mm(aa,u[j^1])
        if b.tobytes() not in seen:
            seen[b.tobytes()] = bb
            pair.append((b,bb))
        else:
            assert same(bb,seen[b.tobytes()])
fixed = [a for a,aa in pair if same(a,aa)]
print("B2 radical and exceptional fixed subgroup:",len(pair),len(fixed),flush=True)
assert (len(pair),len(fixed))==(16,4)
v = next(a for a in fixed if not same(mm(a,a),I))
n23 = mm(n[1],n[2])
gs = [mm(x[0],x[3]),v,mm(n[0],n[3]),mm(n23,n23)]
tabs = [table(g) for g in gs]
seen = {int(I[basis.index((2,0,0,0))])}
layer = np.array(list(seen),dtype=np.uint32)
while len(layer):
    new = set(map(int,np.unique(np.concatenate([act(t,layer) for t in tabs]))))-seen
    seen.update(new)
    layer = np.fromiter(new,dtype=np.uint32)
    assert len(seen)<=100000
pt = np.array(sorted(seen),dtype=np.uint32)
print("Highest short-root orbit:",len(pt),flush=True)
assert len(pt)==1755
pp = np.array([np.searchsorted(pt,act(t,pt)) for t in tabs],dtype=np.int16)
ii = np.arange(len(pt),dtype=np.int16)
assert all(same(np.sort(p),ii) for p in pp)
def asgroup(ps): return PermutationGroup([Permutation(p.tolist()) for p in ps])
size = int(asgroup(pp).order())
assert size==35942400
work = Path(tempfile.mkdtemp(prefix="ru-cyclic-",dir="."))
np.savez_compressed(work/"ree.npz",pt=pt,pp=pp,gs=gs)
print("Ree order",size,"packed generator columns",np.array(gs).tolist(),"work",work,flush=True)

def ip(a): return np.argsort(a).astype(np.int16)
def pw(a,k):
    b = ii
    while k:
        if k&1: b=b[a]
        k//=2
        if k: a=a[a]
    return b
def po(a):
    mask=np.ones(len(a),dtype=bool)
    from math import lcm
    m=1
    for i in range(len(a)):
        if mask[i]:
            j=i; d=0
            while mask[j]:
                mask[j]=False; d+=1; j=a[j]
            m=lcm(m,d)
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
for j in range(100):
    g=rand()
    z=w[ip(g)[w[g]]]
    m=po(z)
    extend(g[pw(z,(m-1)//2)] if m%2 else pw(z,m//2))
print("Constructed reflection centralizer subgroup",len(found),flush=True)

l2=None
tried=0
tp=[pw(t,k) for k in (1,2,3,4,5,6)]
for a in found.values():
    if same(a,ii) or not same(a[a[a]],ii): continue
    tried+=1
    if not all(any(same(pw(y,d),ii) for d in (5,12,13))
               for tk in tp for y in (a[tk],)):
        continue
    if asgroup([t,w,a]).order()==7800:
        l2=[t,w,a]
        break
print("Order-three candidates tried",tried,"certified order-7800 subgroup",l2 is not None,flush=True)
if l2 is not None:
    np.savez_compressed(work/"l2.npz",l2=l2)
    unused=np.ones(len(ii),dtype=bool)
    oo=[]
    while np.any(unused):
        layer=np.flatnonzero(unused)[:1]
        unused[layer]=False
        parts=[layer]
        while len(layer):
            ds=np.unique(np.concatenate([g[layer] for g in l2]))
            layer=ds[unused[ds]]
            unused[layer]=False
            parts.append(layer)
        oo.append(np.unique(np.concatenate(parts)))
    print("Subgroup orbits on 1755:",[len(b) for b in oo],flush=True)
    from itertools import chain
    picks=[a for k in range(1,len(oo)+1) for a in combinations(oo,k)
           if sum(map(len,a))==780]
    for index,pick in enumerate(picks):
        start=np.zeros(len(ii),dtype=np.uint8)
        start[np.concatenate(pick)]=1
        blocks=[start]
        ix={np.packbits(start).tobytes():0}
        invs_pp=[ip(p) for p in pp]
        acts=[]
        for block in blocks:
            row=[]
            for g in invs_pp:
                y=block[g]
                key=np.packbits(y).tobytes()
                if key not in ix:
                    ix[key]=len(blocks)
                    blocks.append(y)
                row.append(ix[key])
            acts.append(row)
            if len(blocks)>2304:
                break
        print("780-subset orbit",index,len(blocks),flush=True)
        if len(blocks)==2304:
            blocks=np.array(blocks,dtype=np.uint8)
            acts=np.array(acts,dtype=np.int16).T
            assert np.all(blocks.sum(axis=0)==1024)
            assert all(same(np.sort(a),np.arange(2304)) for a in acts)
            common=blocks.astype(np.int32)@blocks[0].astype(np.int32)
            print("Intersections with first 780-block:",list(zip(*[a.tolist() for a in np.unique(common,return_counts=True)])),flush=True)
            np.savez_compressed(work/f"blocks{index}.npz",blocks=blocks,acts=acts)
```
