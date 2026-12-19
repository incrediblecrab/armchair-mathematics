```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from random import Random
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# McL:2 as the automorphism group of the 275-vertex McLaughlin graph.
# The same coordinates extend to the 276-point action of Co3.
rng = Random(898128000)
poly = sum(1 << i for i in (0,1,5,6,7,9,11))
code = {0}
for i in range(12):
    v = (poly << i) | (1 << 23)
    code.update([w ^ v for w in code])
hept = sorted(w ^ (1 << 23) for w in code if w.bit_count()==8 and w >> 23)
B = [w for w in hept if w >> 22]
D = [w for w in hept if not w >> 22]
assert (len(B),len(D))==(77,176)
blocks = B+D
N = 275
A = [0]*N
def join(i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i
for j,w in enumerate(blocks):
    for i in range(22):
        if ((w>>i)&1) ^ (j<77): join(i,22+j)
for i,j in combinations(range(253),2):
    if (blocks[i]&blocks[j]).bit_count()==(3 if i<77<=j else 1):
        join(22+i,22+j)
assert all(m.bit_count()==112 for m in A)
assert all((A[i]&A[j]).bit_count()==(30 if A[i]>>j&1 else 56)
           for i,j in combinations(range(N),2))

def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m-=v

def iso(parts,splitters):
    stack=list(splitters)
    while stack:
        l,r=stack.pop()
        out=[]
        for x,y in parts:
            if x&(x-1)==0:
                out.append((x,y))
                continue
            L,R=defaultdict(int),defaultdict(int)
            for i in bits(x): L[(A[i]&l).bit_count()] |= 1<<i
            for i in bits(y): R[(A[i]&r).bit_count()] |= 1<<i
            if L.keys()!=R.keys() or any(v.bit_count()!=R[k].bit_count() for k,v in L.items()):
                return None
            if len(L)==1:
                out.append((x,y))
            else:
                z=sorted(((v,R[k]) for k,v in L.items()),key=lambda t:-t[0].bit_count())
                out.extend(z)
                stack.extend(z[1:])
        parts=out
    cand=[(x.bit_count(),k) for k,(x,y) in enumerate(parts) if x&(x-1)]
    if not cand:
        g=[0]*N
        for x,y in parts: g[x.bit_length()-1]=y.bit_length()-1
        if all(sum(1<<g[j] for j in bits(A[i]))==A[g[i]] for i in range(N)):
            return g
        return None
    _,k=min(cand)
    x,y=parts[k]; u=x&-x
    ys=list(bits(y)); rng.shuffle(ys)
    for j in ys:
        v=1<<j
        z=iso(parts[:k]+[(u,v),(x^u,y^v)]+parts[k+1:],[(u,v)])
        if z is not None: return z
    return None

def arr(x): return np.asarray(x,dtype=np.uint16)
def raw(p): return arr(p.array_form)
def sym(x): return Permutation(x.tolist(),size=len(x))
def inv(x): return np.argsort(x).astype(np.uint16)
I=arr(range(N))
def powers(a):
    v=[I]; b=a
    while not np.array_equal(b,I):
        v.append(b); b=a[b]
    return v
def addgen(gs,S,a):
    g=sym(a)
    if S is None or not S.contains(g):
        gs.append(a)
        return PermutationGroup([sym(x) for x in gs])
    return S
def draw(S): return raw(S.coset_unrank(rng.randrange(int(S.order()))))

full=(1<<N)-1
J=None; jgens=[]
while J is None or J.order()!=1796256000:
    g=arr(iso([(full,full)],[]))
    J=addgen(jgens,J,g)
    assert 1796256000%int(J.order())==0
    print("McL:2 generated order",J.order(),flush=True)
T=None; tgens=[]
while T is None or T.order()!=898128000:
    g=draw(J)
    T=addgen(tgens,T,g[g])
    assert 898128000%int(T.order())==0

# A graph automorphism is uniquely recoverable from the images of the 22 point vertices.
def compressed(g):
    images=g[:22].tolist()
    d={sum(1<<i for i,j in enumerate(images) if A[v]>>j&1):v
       for v in range(N) if v not in images}
    assert len(d)==253
    assert images+[d[A[v]&((1<<22)-1)] for v in range(22,N)]==g.tolist()
    return images
print("McL:2 generator point images",list(map(compressed,jgens)),flush=True)
print("McL generator point images",list(map(compressed,tgens)),flush=True)

# The 23-cycle of the punctured Golay code acts on the regular two-graph.
# Point 22 of the Witt design is vertex 275 in this extension.
def shift(w): return ((w<<1)&((1<<23)-1)) | (w>>22)
coord=list(range(22))+[275]
perm=[None]*276
for i in range(23): perm[coord[i]]=coord[(i+1)%23]
for i,w in enumerate(blocks): perm[22+i]=22+blocks.index(shift(w))
Aext=A+[0]
def edge(i,j): return Aext[i]>>j&1
switch=[edge(perm[275],perm[i]) for i in range(276)]
assert all(edge(i,j)^edge(perm[i],perm[j])==switch[i]^switch[j]
           for i,j in combinations(range(276),2))
co=PermutationGroup([Permutation(g.tolist()+[275]) for g in jgens]+[Permutation(perm)])
assert co.order()==495766656000
print("Co3 order",co.order(),"point stabilizer order",J.order(),flush=True)

def orbit(a,gs):
    q=[a]; C={a.tobytes()}
    edges=[(g,inv(g)) for g in gs]
    while q:
        b=q.pop()
        for g,gi in edges:
            v=g[b[gi]]
            k=v.tobytes()
            if k not in C: C.add(k); q.append(v)
    return C

def centralizer(a,expected):
    # Bray generators; completion is certified by the orbit-stabilizer order.
    H=None; gs=[]
    while H is None or H.order()!=expected:
        g=draw(J); gi=inv(g)
        P=powers(a[g[a[gi]]])
        m=len(P)
        h=P[m//2] if m%2==0 else gi[P[(m-1)//2]]
        assert np.array_equal(h[a],a[h])
        H=addgen(gs,H,h)
        assert expected%int(H.order())==0
    return H

while True:
    g=draw(T); P=powers(g)
    if len(P)%2: continue
    z=P[len(P)//2]
    C=orbit(z,jgens)
    if len(C)%2: break
H=centralizer(z,1796256000//len(C))
print("central inner involution: |class in J|, |C_J(z)|",len(C),H.order(),flush=True)

# Extend a 2-subgroup inside its normalizer. Every proper subgroup of a
# finite 2-group is properly contained in its normalizer.
qgens=[z]
Q={I.tobytes():I,z.tobytes():z}
target=1796256000&-1796256000
while len(Q)<target:
    old=len(Q)
    for v in H.generate_schreier_sims(af=True):
        h=arr(v)
        if h.tobytes() in Q: continue
        hi=inv(h)
        if not all(h[u[hi]].tobytes() in Q for u in qgens): continue
        b=h
        while b.tobytes() not in Q:
            c=b[b]
            if np.array_equal(b,c): break
            b=c
            # Repeated squaring must kill the odd part to land in Q.
            if not any(len(powers(h))==1<<e for e in range(9)): break
        if b.tobytes() not in Q: continue
        base=list(Q.values())
        b=h
        while b.tobytes() not in {x.tobytes() for x in base}:
            for x in base:
                y=b[x]; Q[y.tobytes()]=y
            b=h[b]
        qgens.append(h)
        assert len(Q)>old and not len(Q)&(len(Q)-1) and target%len(Q)==0
        break
    assert old<len(Q)
print("McL:2 Sylow 2 order",len(Q),flush=True)

invol=[v for v in Q.values() if not np.array_equal(v,I) and np.array_equal(v[v],I)]
classes=[]
for v in invol:
    if any(v.tobytes() in c for a,inner,c in classes): continue
    inner=T.contains(sym(v))
    c=orbit(v,tgens if inner else jgens)
    classes.append((v,inner,c))
classes.sort(key=lambda t:(not t[1],len(t[2]),t[0].tobytes()))
assert sum(sum(h.tobytes() in c for h in invol) for _,_,c in classes)==len(invol)
print("Sylow involutions",len(invol),"inner/outer classes",
      Counter("inner" if f else "outer" for _,f,_ in classes),flush=True)
for a,inner,c in classes:
    label=("T" if inner else "O")+"2/"+str(len(c))
    data=[]
    for h,hinner,hc in classes:
        if not hinner: continue
        k=sum(h[np.frombuffer(b,dtype=np.uint16)].tobytes() in c for b in c)
        data.append((len(hc),k))
    print("McL",label,"fixed vertices",int(np.count_nonzero(a==I)),
          "k(h) by inner involution class size",data,
          "|H intersect T|",898128000//len(c),
          "alpha first 22 images",compressed(a),flush=True)
print("McL involution census complete; no assertion here about untested Co3 classes.",flush=True)
```
