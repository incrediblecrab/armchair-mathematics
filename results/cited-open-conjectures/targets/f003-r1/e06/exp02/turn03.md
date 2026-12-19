```python
import itertools
import math
import random
from collections import Counter, deque

import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the Hall-Janko graph from the 63 anisotropic lines and a
# 36-element orbit of PSL(2,7) subgroups in PSU(3,3).
def add(x, y):
    return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)

def mul(x, y):
    a, b, c, d = x % 3, x // 3, y % 3, y // 3
    return (a*c-b*d) % 3 + 3*((a*d+b*c) % 3)

def bar(x):
    return x % 3 + 3*((-x//3 if x % 3 == 0 else -(x//3)) % 3)

inv = [0] + [next(y for y in range(1,9) if mul(x,y)==1) for x in range(1,9)]

def norm(v):
    s = inv[next(x for x in v if x)]
    return tuple(mul(s,x) for x in v)

def ip(v,w):
    a,b,c = (mul(bar(x),y) for x,y in zip(v,w))
    return add(a,add(b,c))

lines = sorted({norm(v) for v in itertools.product(range(9),repeat=3)
                if any(v) and ip(v,v)})
assert len(lines)==63
li = {v:i for i,v in enumerate(lines)}
invols = []
for v in lines:
    image = []
    for w in lines:
        s = mul(inv[ip(v,v)],ip(v,w))
        image.append(li[norm(tuple(add(y,mul(s,x)) for x,y in zip(v,w)))])
    invols.append(Permutation(image))
assert all(p.order()==2 for p in invols)
hgens = []
for p in invols:
    if hgens and H.contains(p): continue
    hgens.append(p)
    H = PermutationGroup(hgens)
    if H.order()==6048: break
assert H.order()==6048 and all(H.contains(p) for p in invols)
rng = random.Random(622)
for trial in range(10000):
    a = rng.choice(invols)
    b = rng.choice(invols)*rng.choice(invols)*rng.choice(invols)
    o = int(b.order())
    if o % 3: continue
    b = b**(o//3)
    if (a*b).order()!=7: continue
    S = PermutationGroup([a,b])
    if S.order()==168: break
else:
    raise RuntimeError("no subgroup of order 168")
start = sum(1<<j for j,p in enumerate(invols) if S.contains(p))
assert start.bit_count()==21

def actmask(s,p):
    r = 0
    while s:
        bit = s & -s
        r |= 1 << p[bit.bit_length()-1]
        s ^= bit
    return r

hg = [p.array_form for p in hgens]
blocks, queue = {start}, deque([start])
while queue:
    s = queue.popleft()
    for p in hg:
        t = actmask(s,p)
        if t not in blocks:
            blocks.add(t)
            queue.append(t)
blocks = sorted(blocks)
assert len(blocks)==36
bi = {s:i for i,s in enumerate(blocks)}

def lift(p):
    return [0]+[1+bi[actmask(s,p)] for s in blocks]+[37+x for x in p]

hg100 = [lift(p) for p in hg]

def orbital_options(vertices, degree):
    pairs = set(itertools.combinations(vertices,2))
    relations = []
    while pairs:
        u,v = min(pairs)
        q = [(u,v)]
        pairs.remove((u,v))
        for x,y in q:
            for g in hg100:
                j,k = sorted((g[x],g[y]))
                if (j,k) in pairs:
                    pairs.remove((j,k))
                    q.append((j,k))
        d,rem = divmod(2*len(q),len(vertices))
        assert not rem
        relations.append((d,q))
    return [sum((relations[k][1] for k in range(len(relations)) if mask>>k&1),[])
            for mask in range(1<<len(relations))
            if sum(d for k,(d,_) in enumerate(relations) if mask>>k&1)==degree]

fixed_edges = [(0,i) for i in range(1,37)] + [
    (i+1,37+j) for i,s in enumerate(blocks) for j in range(63) if s>>j&1]
graphs = []
for R,Q in itertools.product(orbital_options(range(1,37),14),
                             orbital_options(range(37,100),24)):
    A = [0]*100
    for x,y in fixed_edges+R+Q:
        A[x] |= 1<<y
        A[y] |= 1<<x
    if all(s.bit_count()==36 for s in A) and all(
            (A[i]&A[j]).bit_count()==(14 if A[i]>>j&1 else 12)
            for i in range(100) for j in range(i)):
        graphs.append(A)
print("SRG_COMPLETIONS",len(graphs),flush=True)

def automorphism(A,root_image):
    def search(cells, fixed, forced):
        if forced:
            a,b = forced
            idx = 0
            choices = [b]
        elif not cells:
            p = [0]*100
            for x,y in fixed: p[x]=y
            return p if all(((A[x]>>u)^(A[y]>>v))&1==0
                            for x,y in fixed for u,v in fixed) else None
        else:
            idx = min(range(len(cells)),key=lambda i:cells[i][0].bit_count())
            s,t = cells[idx]
            a = (s&-s).bit_length()-1
            choices = []
            while t:
                bit = t&-t
                t ^= bit
                choices.append(bit.bit_length()-1)
            rng.shuffle(choices)
        for b in choices:
            s,t = cells[idx]
            rest = cells[:idx]+cells[idx+1:]
            if s!=1<<a: rest.append((s^(1<<a),t^(1<<b)))
            queue, added = [(a,b)],[]
            while queue:
                x,y = queue.pop()
                if any(((A[x]>>u)^(A[y]>>v))&1 for u,v in added): break
                added.append((x,y))
                new = []
                for s,t in rest:
                    s1,t1 = s&A[x],t&A[y]
                    if s1.bit_count()!=t1.bit_count(): break
                    for l,r in ((s1,t1),(s^s1,t^t1)):
                        if not l: continue
                        if l&(l-1): new.append((l,r))
                        else: queue.append((l.bit_length()-1,r.bit_length()-1))
                else:
                    rest=new
                    continue
                break
            else:
                g=search(rest,fixed+added,None)
                if g is not None: return g
        return None
    return search([((1<<100)-1,(1<<100)-1)],[],(0,root_image))

for A in graphs:
    mover = automorphism(A,1)
    if mover is None: continue
    gs = [Permutation(g) for g in hg100+[mover]]
    G = PermutationGroup(gs)
    for _ in range(24):
        if G.order()==1209600: break
        p = automorphism(A,0)
        if p is not None and not G.contains(Permutation(p)):
            gs.append(Permutation(p))
            G=PermutationGroup(gs)
    if G.order()==1209600: break
else:
    raise RuntimeError("no Hall-Janko action of full order")
T=G.derived_subgroup()
assert T.order()==604800 and T.is_transitive()
outergen=next(g for g in gs if not T.contains(g))
print("GROUP_CERT",G.order(),T.order(),"base",G.base,flush=True)

# Enumerate T by unique BSGS products, and form its other coset. Base-image
# keys are injective on the whole group, not just on each conjugacy class.
I=np.arange(100,dtype=np.uint8)
E=I[None,:]
for tr in reversed(T.basic_transversals):
    E=np.concatenate([np.asarray(g.array_form,dtype=np.uint8)[E] for g in tr.values()])
O=np.asarray(outergen.array_form,dtype=np.uint8)[E]
sets=[E,O]
B=np.array(G.base,dtype=int)
assert 100**len(B)<2**64 and len(E)==604800

def key(images):
    r=np.zeros(images.shape[:-1],dtype=np.uint64)
    for j in range(len(B)):
        r=r*100+images[...,j]
    return r

keys=[key(R[:,B]) for R in sets]
sorting=[np.argsort(k) for k in keys]
sortedkeys=[k[s] for k,s in zip(keys,sorting)]
assert all(np.all(k[1:]>k[:-1]) for k in sortedkeys)
assert not len(np.intersect1d(*sortedkeys,assume_unique=True))

def lookup(side,k):
    j=np.searchsorted(sortedkeys[side],k)
    assert np.array_equal(sortedkeys[side][j], k)
    return sorting[side][j]

chunk=32768
invB=np.empty((len(E),len(B)),np.uint8)
for lo in range(0,len(E),chunk):
    invB[lo:lo+chunk]=np.argsort(E[lo:lo+chunk],axis=1)[:,B]

labels=[np.full(len(E),-1,dtype=np.int16) for _ in range(2)]
classes=[]
for side,R in enumerate(sets):
    remaining=np.arange(len(R))
    while len(remaining):
        r=int(remaining[0])
        c=R[r]
        i=len(classes)
        central=0
        for lo in range(0,len(E),chunk):
            t=E[lo:lo+chunk]
            idx=lookup(side,key(np.take_along_axis(t,c[invB[lo:lo+chunk]],axis=1)))
            assert np.all((labels[side][idx]==-1)|(labels[side][idx]==i))
            labels[side][idx]=i
            central+=np.count_nonzero(idx==r)
        members=remaining[labels[side][remaining]==i]
        remaining=remaining[labels[side][remaining]<0]
        assert len(members)*central==len(E)
        classes.append((side,c,members,central))

def findclass(side,p):
    return int(labels[side][lookup(side,key(p[B]))])

ids=findclass(0,I)
pows=[]
for side,c,_,_ in classes:
    p=c
    seq=[ids]
    while not np.array_equal(p,I):
        seq.append(findclass(side*(len(seq)%2),p))
        p=p[c]
    pows.append(seq)
print("CLASS_MASS",[(sum(len(m) for s,c,m,z in classes if s==side),
                      sum(s==side for s,c,m,z in classes)) for side in range(2)],
      "id",ids,flush=True)

summary=Counter()
for i,(side,c,members,z) in enumerate(classes):
    seq=pows[i]
    n=len(seq)
    if not any(n%k==0 for k in range(2,math.isqrt(n)+1)): continue
    R=sets[side]
    units=[k for k in range(2,n) if math.gcd(n,k)==1 and seq[k]==i]
    # N_D = number of b in C with b*d in C for one fixed d in D.
    # For outer C, T-class labels refine the J-classes, harmless for both sums.
    N=[]
    for sd,d,md,zd in classes:
        if sd:
            N.append(0)
        else:
            dk=key(R[members[:,None],d[B][None,:]])
            N.append(int(np.count_nonzero(labels[side][lookup(side,dk)]==i)))
    assert N[ids]==len(members)
    assert sum(v*len(cs[2]) for v,cs in zip(N,classes))==len(members)**2
    mark={j for powers in pows if i in powers for j in powers if j!=ids}
    if not side:
        # Only cyclic overgroups in the stipulated J=T.
        mark={j for h,powers in enumerate(pows) if classes[h][0]==0 and i in powers
              for j in powers if j!=ids}
    fusion=np.zeros(len(classes),dtype=np.int64)
    for s,U in enumerate(sets[:1+side]):
        comm=np.all(U[:,c[B]]==c[U[:,B]],axis=1)
        fusion+=np.bincount(labels[s][comm],minlength=len(classes))
    assert sum(fusion)==z*(1+side)
    K=sum(int(fusion[j])*v for j,v in enumerate(N) if j!=ids)
    hits=[(j,N[j]) for j in sorted(mark) if N[j]]
    print("J2",("out" if side else "in"),"class",i,"order",n,"size",len(members),
          "central_J",sum(fusion),"unit",units[:1],"marked_hit",hits[:1],"K",K,
          flush=True)
    if not units: print("NO_UNIT_DATA",i,"N",N,"fusion",fusion.tolist(),flush=True)
    summary[side,"composite"]+=1
    summary[side,"no_unit"]+=not bool(units)
    summary[side,"latin"]+=K==0
print("J2_SUMMARY",dict(summary))
```
