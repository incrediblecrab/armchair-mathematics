```python
from itertools import product, permutations
from collections import Counter
from fractions import Fraction
from pathlib import Path
import tempfile
import numpy as np

# Reconstruct the point stabilizer, then use its two nontrivial suborbits.
# No character-table files are needed for this computation of delta.
work = Path(tempfile.mkdtemp(prefix="ru4060-", dir="."))
print("artifact directory:", work, flush=True)
short = [(0,)*i + (s,) + (0,)*(3-i) for i in range(4) for s in (-2,2)]
short += list(product((-1,1), repeat=4))
long = set(permutations((2,2,0,0))) | set(permutations((-2,-2,0,0))) | set(permutations((-2,2,0,0)))
roots = set(short) | long
a1,a2,a3,a4 = (0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def act(m,x):
    r = 0
    while x:
        j = x & -x
        r ^= m[j.bit_length()-1]
        x ^= j
    return r
def mul(m,n): return tuple(act(m,v) for v in n)
def rootelt(a):
    # Short-root ideal in the F4 adjoint module in characteristic two.
    m = [1<<i for i in range(26)]
    for i,b in enumerate(short):
        if b == neg(a):
            k4 = a[0]
            k3 = sum((a[j]+k4)//2 for j in (1,2,3))
            m[i] ^= (1<<short.index(a)) | ((k3%2)<<24) | ((k4%2)<<25)
        elif add(a,b) in short and add(neg(a),b) not in roots:
            m[i] ^= 1<<short.index(add(a,b))
    if a in short:
        for i,b in enumerate((a3,a4),24):
            if (2*dot(a,b)//dot(b,b))%2:
                m[i] ^= 1<<short.index(a)
    return tuple(m)
def refl(a):
    x = rootelt(a)
    return mul(x,mul(rootelt(neg(a)),x))
w = mul(refl(a2),refl(a3))
mats = [mul(rootelt(a1),rootelt(a4)),
        mul(rootelt(a2),mul(rootelt(a3),rootelt(add(a2,a3)))),
        mul(refl(a1),refl(a4)),mul(w,w)]
v = 1<<short.index((2,0,0,0))
vs, pos = [v], {v:0}
for x in vs:
    for m in mats:
        y = act(m,x)
        if y not in pos:
            pos[y] = len(vs)
            vs.append(y)
            assert len(vs)<=1755, "unexpected highest-weight orbit"
assert len(vs)==1755
h = np.array([[pos[act(m,x)] for x in vs] for m in mats],dtype=np.uint16)
one = np.arange(1755,dtype=np.uint16)
def order(p):
    from math import lcm
    seen = bytearray(len(p))
    r = 1
    for i in range(len(p)):
        if not seen[i]:
            j,k = i,0
            while not seen[j]:
                seen[j]=1
                j=int(p[j])
                k+=1
            r=lcm(r,k)
    return r
rng = np.random.default_rng(4060)
def word():
    p = one
    for i in rng.integers(len(h), size=65):
        p=h[i][p]
    return p
def prime_element(q):
    for _ in range(2500):
        p=word()
        o=order(p)
        if o%q==0:
            t=one
            for _ in range(o//q): t=p[t]
            return t
    raise ValueError(("missing order",q))
def orbit(gens,i,used):
    o=[i]
    used[i]=1
    for j in o:
        for g in gens:
            k=int(g[j])
            if not used[k]:
                used[k]=1
                o.append(k)
    return o
x,y = prime_element(5),prime_element(13)
for trial in range(12000):
    t=word()
    u=t[y[np.argsort(t)]]
    if order(x[u]) not in (2,3,4,5,6,12,13): continue
    used=bytearray(1755)
    o=orbit((x,u),0,used)
    if len(o)==1755: continue
    parts=[o]+[orbit((x,u),i,used) for i in range(1755) if not used[i]]
    print("order-5,13 subgroup orbit lengths:",list(map(len,parts)),flush=True)
    break
else:
    raise RuntimeError("no intransitive <5,13> subgroup")
# The union of the shortest orbits is invariant under the subgroup normalizer.
mask=np.zeros(1755,dtype=np.uint8)
for o in parts:
    if len(o)==min(map(len,parts)): mask[o]=1
assert 0<mask.sum()<1755
invh=np.argsort(h,axis=1)
masks,lookup=[mask],{np.packbits(mask).tobytes():0}
edges=[]
for z in masks:
    row=[]
    for inv in invh:
        zz=z[inv]
        key=np.packbits(zz).tobytes()
        if key not in lookup:
            lookup[key]=len(masks)
            masks.append(zz)
            assert len(masks)<=4608
        row.append(lookup[key])
    edges.append(row)
print("second suborbit degree:",len(masks),flush=True)
assert len(masks)==2304
h2=np.array(edges,dtype=np.uint16).T
gens=np.concatenate((np.zeros((4,1),dtype=np.uint16),1+h,1756+h2),axis=1)
np.save(work/"Hgens.npy",gens)
print("H acts on 1+1755+2304; generators saved",flush=True)

# For h in H let F(h) be its number of fixed points on all 4060 points.
# delta = E_H[(F-1)/F] = E_{H_a}[1/F] + E_{H_b}[1/F],
# where a,b represent the two nontrivial H-orbits. This reduces 35,942,400
# elements to two stabilizers of orders 20,480 and 15,600.
I=np.arange(4060,dtype=np.uint16)
def stabilizer_distribution(pt,expected):
    trans={pt:I}
    pts=[pt]
    for i in pts:
        for g in gens:
            j=int(g[i])
            if j not in trans:
                trans[j]=g[trans[i]]
                pts.append(j)
    assert len(pts)*expected==35942400
    base=np.array([1,2,3,100,1000,1756,2000,3100,4059])
    sg=[]
    def forms():
        keys=[tuple(map(int,base))]
        seen={keys[0]}
        parent=[-1]; label=[-1]
        for q,k in enumerate(keys):
            for j,g in enumerate(sg):
                t=tuple(int(g[i]) for i in k)
                if t not in seen:
                    seen.add(t); keys.append(t); parent.append(q); label.append(j)
        return parent,label,seen
    parent,label,seen=forms()
    for _ in range(200):
        i=pts[int(rng.integers(len(pts)))]
        g=gens[int(rng.integers(len(gens)))]
        s=np.argsort(trans[int(g[i])])[g[trans[i]]].astype(np.uint16)
        if tuple(map(int,s[base])) in seen: continue
        sg.append(s)
        parent,label,seen=forms()
        if len(parent)==expected: break
    assert len(parent)==expected,(pt,len(parent),expected)
    hist=Counter()
    # Enumerate exactly, with no cycle-type or conjugacy-class assumptions.
    fix=np.zeros(expected,dtype=np.int32)
    for start in range(0,len(I),256):
        block=I[start:start+256]
        images=np.empty((expected,len(block)),dtype=np.uint16)
        images[0]=block
        for j in range(1,expected):
            images[j]=sg[label[j]][images[parent[j]]]
        fix+=np.count_nonzero(images==block,axis=1)
    hist=Counter(map(int,fix))
    print("stabilizer",expected,"histogram (F,frequency):",sorted(hist.items()),flush=True)
    return sum(Fraction(count,expected*f) for f,count in hist.items())
delta=stabilizer_distribution(1,20480)+stabilizer_distribution(1756,15600)
G=35942400*4060
D=delta*G
assert D.denominator==1
print("|Ru|, D, delta, 325D-89|Ru|:",G,D,delta,325*D-89*G)
```
