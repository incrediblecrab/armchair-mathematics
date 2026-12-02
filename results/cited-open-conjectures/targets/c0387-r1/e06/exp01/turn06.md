```python
from itertools import product, permutations
from functools import lru_cache
from math import comb, prod
from collections import Counter
import random
import numpy as np

# Test a larger structural exclusion than "missing matchings": each two-step
# relation is complete, but each single interface has an arbitrary arc set.
# Start with the product braid fan on layer heights modulo layer constants.
# A ray (i,H) raises the nonempty proper high set H by one. Mark its edge
# to (i+1,T) iff the block (complement H) x T contains no arc. Subdivide
# these original edges in decreasing order of bottom-set size, then top-set
# size. Check linearity of the actual cost on EVERY resulting maximal cone.
rng = random.Random(261006421)

def twofull(a,b):
    return all(union(b[j] for j in bits(row)) == union(b) for row in a)

def union(seq):
    z=0
    for v in seq:
        z|=v
    return z

@lru_cache(None)
def bits(m):
    return tuple(i for i in range(m.bit_length()) if m>>i&1)

def graph(shape):
    r=len(shape)
    while True:
        E=[]
        for i,a in enumerate(shape):
            b=shape[(i+1)%r]
            p=rng.choice((0.42,0.55,0.65,0.75,0.85))
            while True:
                rows=tuple(sum((rng.random()<p)<<v for v in range(b)) for _ in range(a))
                if all(rows) and union(rows)==(1<<b)-1 and any(x!=(1<<b)-1 for x in rows):
                    break
            E.append(rows)
        if all(twofull(E[i-1],E[i]) for i in range(r)):
            return E

@lru_cache(None)
def braid(a):
    chains=[]
    for p in permutations(range(a)):
        z=0
        chain=[]
        for u in p[:-1]:
            z|=1<<u
            chain.append(z)
        chains.append(tuple(chain))
    return chains

def data(shape,E):
    r=len(shape)
    ids={}
    rays=[]
    for i,a in enumerate(shape):
        for H in range(1,(1<<a)-1):
            ids[i,H]=len(rays)
            rays.append(tuple(tuple(int(i==j and H>>v&1) for v in range(b))
                              for j,b in enumerate(shape)))
    marks=[]
    for i,a in enumerate(shape):
        j=(i+1)%r
        for H in range(1,(1<<a)-1):
            S=((1<<a)-1)^H
            reach=union(E[i][u] for u in bits(S))
            for T in range(1,(1<<shape[j])-1):
                if not reach&T:
                    marks.append((i,-S.bit_count(),-T.bit_count(),ids[i,H],ids[j,T]))
    return ids,rays,sorted(marks)

def tight(shape,E,x):
    val=0
    masks=[]
    for i,rows in enumerate(E):
        j=(i+1)%len(shape)
        dif=[x[j][v]-x[i][u] for u,row in enumerate(rows) for v in bits(row)]
        m=max(dif)
        masks.append(sum(1<<l for l,t in enumerate(dif) if t==m))
        val+=m
    return val,masks

def fan(shape,E):
    ids,rays,marks=data(shape,E)
    r=len(shape)
    s=sum(shape)-r
    cones=[sum(1<<ids[i,H] for i,chain in enumerate(chains) for H in chain)
           for chains in product(*(braid(a) for a in shape))]
    for _,_,_,u,v in marks:
        uv=(1<<u)|(1<<v)
        new=1<<len(rays)
        rays.append(tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(rays[u],rays[v])))
        cells=[]
        for c in cones:
            if c&uv==uv:
                cells.extend(((c^(1<<u))|new,(c^(1<<v))|new))
            else:
                cells.append(c)
        cones=cells
    weights=[tight(shape,E,x) for x in rays]
    assert all(w==1 for w,m in weights)
    full=[(1<<sum(m.bit_count() for m in rows))-1 for rows in E]
    peak=len(cones)
    for c in cones:
        m=full[:]
        for j in bits(c):
            for i,w in enumerate(weights[j][1]):
                m[i]&=w
        assert all(m),("nonlinear",shape,E,c)
    faces=set(cones)
    f=[0]*(s+1)
    for d in range(s,-1,-1):
        f[d]=len(faces)
        if d:
            faces={c^(1<<j) for c in faces for j in bits(c)}
    h=[sum((-1)**(j-d)*comb(s-d,j-d)*f[d] for d in range(j+1)) for j in range(s+1)]
    assert h==h[::-1]
    return len(marks),peak,h

@lru_cache(None)
def box(widths):
    return np.indices(widths,dtype=np.int16).reshape(len(widths),-1)

def direct(shape,E,k):
    r=len(shape)
    pred=[[[u for u,row in enumerate(rows) if row>>v&1]
           for v in range(shape[(i+1)%r])] for i,rows in enumerate(E)]
    AV=box((k+1,)*shape[0])
    total=0
    for A in AV[:,AV.min(axis=0)==0].T:
        hi=np.array([A[S].min() for S in pred[0]])
        lo=np.array([A[list(bits(row))].max()-k for row in E[-1]])
        bottom=int(A.max())-k
        if r==2:
            total+=prod(max(0,int(h-l+1)) for h,l in zip(hi,lo))
        elif r==3:
            B=box(tuple(int(z-bottom+1) for z in hi))+bottom
            v=np.ones(B.shape[1],dtype=np.int64)
            for S,l in zip(pred[1],lo):
                v*=np.maximum(0,1+B[S].min(axis=0)-l)
            total+=int(v.sum())
        else:
            assert r==4
            C=box((1-bottom,)*shape[2])+bottom
            v=np.ones(C.shape[1],dtype=np.int64)
            for row,h in zip(E[1],hi):
                v*=np.maximum(0,1+h-C[list(bits(row))].max(axis=0))
            for S,l in zip(pred[2],lo):
                v*=np.maximum(0,1+C[S].min(axis=0)-l)
            total+=int(v.sum())
    assert (2*k+1)**(sum(shape)-1)<2**63
    return total

def gamma(h,s):
    g=[]
    for i in range(s//2+1):
        g.append(h[i]-sum(comb(s-2*j,i-j)*z for j,z in enumerate(g)))
    return tuple(g)

for shape,reps in [((3,4),40),((4,5),4),((2,3,4),18),((3,3,3),15),
                   ((2,3,2,4),12),((3,3,3,3),4),((3,4,3,4),1)]:
    s=sum(shape)-len(shape)
    hist=Counter()
    marked=facets=nonmatching=0
    witness=None
    for rep in range(reps):
        E=graph(shape)
        m,f,h=fan(shape,E)
        marked+=m
        facets+=f
        L=[direct(shape,E,k) for k in range(s//2+1)]
        assert h[:len(L)]==[sum((-1)**j*comb(sum(shape),j)*L[i-j] for j in range(i+1))
                             for i in range(len(L))]
        g=gamma(h,s)
        assert min(g)>=0
        hist[g]+=1
        many=any(any(shape[(i+1)%len(shape)]-row.bit_count()>=2 for row in rows)
                 or any(sum(not(row>>j&1) for row in rows)>=2
                        for j in range(shape[(i+1)%len(shape)])) for i,rows in enumerate(E))
        nonmatching+=many
        if many and witness is None:
            witness=(E,L,h,g,m,f)
    print(shape,"graphs",reps,"not_matching_deletions",nonmatching,
          "edge_subdivisions",marked,"maximal_cones_certified",facets,
          "minima",tuple(map(min,zip(*hist))),flush=True)
    if shape==(3,4,3,4):
        print("explicit_rows_L_h_gamma_subdivisions_facets",witness)
```
