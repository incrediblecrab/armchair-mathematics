```python
from collections import Counter
from fractions import Fraction
from itertools import product, permutations, combinations
from math import comb
import random
import numpy as np

# Adjoint Chevalley matrices for F4 over F2. Roots have doubled coordinates.
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def add(a,b,k=1):
    return tuple(x+k*y for x,y in zip(a,b))
def neg(a):
    return tuple(-x for x in a)
roots = set(product((-1,1), repeat=4))
for v in [(2,0,0,0), (2,2,0,0)]:
    roots.update(tuple(a*b for a,b in zip(p,s)) for p in permutations(v)
                 for s in product((-1,1),repeat=4))
roots = sorted(roots)
assert len(roots)==48
idx = {v:i for i,v in enumerate(roots)}
A = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
eye = tuple(1<<j for j in range(52))
def act(M,v):
    z=0
    while v:
        t=v&-v
        z ^= M[t.bit_length()-1]
        v -= t
    return z
def mm(P,Q):
    return tuple(act(P,c) for c in Q)
def X(a):
    # h_a is expressed in the basis of simple coroots, before reduction mod 2.
    # All coroots below are in one common scaling.
    cor=lambda r: tuple(8*x//dot(r,r) for x in r)
    from sympy import Matrix
    h = Matrix([cor(r) for r in A]).T.inv()*Matrix(cor(a))
    assert all(c.q==1 for c in h)
    hbits=sum((int(c)%2)<<(48+j) for j,c in enumerate(h))
    cols=list(eye)
    for j,b in enumerate(roots):
        if b==neg(a):
            cols[j] ^= hbits ^ (1<<idx[a])
        elif b!=a:
            p=0
            while add(b,a,-p-1) in idx:
                p+=1
            k=1
            while (c:=add(b,a,k)) in idx:
                if comb(p+k,k)%2:
                    cols[j] ^= 1<<idx[c]
                k+=1
    for j,b in enumerate(A):
        if (2*dot(a,b)//dot(b,b))%2:
            cols[48+j] ^= 1<<idx[a]
    assert mm(cols,cols)==eye
    return tuple(cols)
U=list(map(X,A))
W=[mm(u,mm(X(neg(a)),u)) for a,u in zip(A,U)]
# Fixed subgroup of the exceptional graph automorphism on the middle B2.
# It interchanges the simple root groups, and hence the indicated Weyl conjugates.
mid=[U[1],U[2],mm(W[1],mm(U[2],W[1])),mm(W[2],mm(U[1],W[2]))]
images={eye:eye}
todo=[eye]
for g in todo:
    for j,u in enumerate(mid):
        v=mm(g,u)
        w=mm(images[g],mid[j^1])
        if v not in images:
            images[v]=w
            todo.append(v)
        else:
            assert images[v]==w
fixed=[g for g in todo if images[g]==g]
assert len(todo)==16 and len(fixed)==4
u=next(g for g in fixed if mm(g,g)!=eye)
w=mm(W[1],W[2])
generators=[mm(U[0],U[3]),mm(W[0],W[3]),u,mm(w,w)]

v=1<<idx[(2,0,0,0)]
w=1<<idx[(1,1,1,1)]
def line(v,w):
    return tuple(sorted((v,w,v^w)))
def orbit(root):
    seen={root:0}
    points=[root]
    perm=[[] for _ in generators]
    for x in points:
        for i,s in enumerate(generators):
            y=(act(s,x[0]),) if len(x)==1 else line(act(s,x[0]),act(s,x[1]))
            if y not in seen:
                seen[y]=len(points)
                points.append(y)
            perm[i].append(seen[y])
    return [np.array(p,dtype=np.uint16) for p in perm]

N=17971200
def inverse(p):
    q=np.empty_like(p)
    q[p]=np.arange(len(p),dtype=p.dtype)
    return q
def check(parents,n,derived):
    I=np.arange(n,dtype=np.uint16)
    if derived:
        # Everything generated here is a commutator or its conjugate.
        core=[]
        for a,b in combinations(parents,2):
            c=inverse(a)[inverse(b)[a[b]]]
            if not np.array_equal(c,I):
                core.append(c)
        gens=core+[inverse(a)[c[a]] for a in parents for c in core]
    else:
        gens=parents
    trans=[None]*n
    trans[0]=I
    points=[0]
    for j in points:
        for s in gens:
            k=int(s[j])
            if trans[k] is None:
                trans[k]=s[trans[j]]
                points.append(k)
    assert len(points)==n
    size=N if derived else 2*N
    target=size//n
    rng=random.Random(2925)
    H=[I]
    known={I.tobytes()}
    hgens=[]
    def insert(p):
        key=p.tobytes()
        if key not in known:
            known.add(key)
            H.append(p)
            assert len(H)<=target
    for attempt in range(1000):
        j=rng.randrange(n)
        s=rng.choice(gens)
        k=int(s[j])
        h=inverse(trans[k])[s[trans[j]]]
        assert h[0]==0
        if h.tobytes() in known:
            continue
        old=len(H)
        hgens.append(h)
        for t in range(old):
            insert(h[H[t]])
        t=old
        while t<len(H):
            for a in hgens:
                insert(a[H[t]])
            t+=1
        if len(H)==target:
            break
    assert len(H)*n==size
    hist=Counter(int(np.count_nonzero(h==I)) for h in H)
    assert 0 not in hist
    # Fixed pairs (coset,g) weighted by 1/fix(g) count each nonderangement once.
    positive=n*sum((Fraction(b,f) for f,b in hist.items()),Fraction())
    assert positive.denominator==1
    D=size-int(positive)
    print("simple" if derived else "full","degree",n,"|H|",len(H),
          "H fixed-point histogram",sorted(hist.items()),"D",D,
          "delta",Fraction(D,size),"325D-89|G|",325*D-89*size,flush=True)
for seed,n in ((line(v,w),2925),((v,),1755)):
    parents=orbit(seed)
    assert len(parents[0])==n
    for derived in (True,False):
        check(parents,n,derived)
```
