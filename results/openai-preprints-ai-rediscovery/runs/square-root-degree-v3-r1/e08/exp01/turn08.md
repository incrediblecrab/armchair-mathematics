```python
from itertools import permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, prod
import numpy as np
import networkx as nx

# Project the FULL high-degree equations onto the C5- and C7-fixed graphs.
# On a p-fixed input, nonfixed Newton monomials cancel modulo p. Each
# surviving monomial uses entire edge orbits, with cost equal to the sum
# of their sizes. Unlike just bounding degree after fixing a fringe,
# enforce the mixed differences involving the 3 individual fringe edges.
def edges(m):
    return [(i,j) for j in range(m) for i in range(j)]
def eid(i,j):
    a,b=sorted((i,j))
    return b*(b-1)//2+a
def mask(E):
    return sum(1<<eid(i,j) for i,j in E)

# Canonical IDs are needed for only 272 fixed graphs. Use exact isomorphism;
# degree sequence and triangle count are merely buckets.
buckets=defaultdict(list)
examples=[]
@lru_cache(None)
def key(H):
    g=nx.Graph()
    g.add_nodes_from(range(8))
    g.add_edges_from(e for i,e in enumerate(edges(8)) if H>>i&1)
    tag=tuple(sorted(dict(g.degree()).values())),sum(nx.triangles(g).values())
    for i in buckets[tag]:
        if nx.is_isomorphic(g,examples[i]):return i
    i=len(examples);examples.append(g);buckets[tag].append(i)
    return i

systems={}
for p in (5,7):
    fringe=edges(8-p)
    big=[mask({tuple(sorted((i,(i+d)%p))) for i in range(p)})
         for d in range(1,(p+1)//2)]
    big += [mask([(i,v) for i in range(p)]) for v in range(p,8)]
    small=[1<<eid(i+p,j+p) for i,j in fringe]
    def unions(v):
        return [sum(x for j,x in enumerate(v) if a>>j&1) for a in range(1<<len(v))]
    ids=np.array([[key(s|b) for b in unions(big)] for s in unions(small)],dtype=int)
    systems[p]=(len(fringe),len(big),ids)
print("union of all cycle-fixed orbit IDs",len(examples),flush=True)

def mob(v):
    a=np.asarray(v,dtype=np.int64).copy()
    for j in range((len(a)-1).bit_length()):
        q=1<<j
        z=a.reshape(-1,2*q)
        z[:,q:]-=z[:,:q]
    return a

@lru_cache(None)
def options(p,D,s):
    small,big,ids=systems[p]
    F=(1<<s)-1
    row=ids[F]
    t=D//p
    low=[u for u in range(len(row)) if u.bit_count()<=t]
    keys=sorted(set(int(row[u]) for u in low))
    # Integer interpolation from a lower Hamming ball in the big variables.
    E=np.zeros((len(keys),len(row)),dtype=np.int64)
    for i,k in enumerate(keys):
        a=mob([int(u in low and row[u]==k) for u in range(len(row))])
        for u in range(len(row)):
            E[i,u]=sum(a[v] for v in low if v&u==v)
    same=[(u,list(row).index(k)) for u,k in enumerate(row)]
    dom=sum(1<<int(k) for k in set(row))
    ans=[]
    for start in range(0,1<<len(keys),4096):
        x=np.arange(start,min(start+4096,1<<len(keys)),dtype=np.int64)
        z=((x[:,None]>>np.arange(len(keys)))&1)@E%p
        ok=(z<=1).all(axis=1)
        for u,v in same:
            if u!=v:ok &= z[:,u]==z[:,v]
        for a in z[ok]:
            val=sum(1<<int(k) for k in set(row) if a[list(row).index(k)])
            assert all((val>>int(k)&1)==b for k,b in zip(row,a))
            # For each labeled fringe of size s, cache its big Newton vector.
            newton={}
            for f,rr in enumerate(ids):
                if f.bit_count()!=s:continue
                vv=[val>>int(k)&1 for k in rr]
                assert all(dom>>int(k)&1 for k in rr)
                newton[f]=mob(vv)%p
            sig=tuple(comb(small,s)*sum(int(b) for u,b in enumerate(a)
                                       if u.bit_count()==i)%p for i in range(big+1))
            ans.append((dom,val,newton,sig))
    return ans

# Given local choices, check the mixed Newton equations when the final
# fringe edge of a Newton mask is first assigned. One representative fringe
# of each size suffices by the symmetry of the three fringe vertices.
@lru_cache(None)
def mixed_masks(p,D,s):
    small,big,ids=systems[p]
    return tuple(u for u in range(1<<big)
                 if p*u.bit_count()<=D and D<p*u.bit_count()+s)

def mixed(p,D,s,choices):
    us=mixed_masks(p,D,s)
    if not us:return True
    F=(1<<s)-1
    cs=[((-1)**(s-f.bit_count()),choices[f.bit_count()][2][f])
        for f in range(F+1)]
    return all(sum(sign*int(a[u]) for sign,a in cs)%p==0 for u in us)

def assignments(p,D,L=None,prior=(0,0)):
    small,big,ids=systems[p]
    opts=[]
    for s in range(small+1):
        a=options(p,D,s)
        if L is not None:
            sig=tuple(L[s+p*i]%p for i in range(big+1))
            a=[v for v in a if v[3]==sig]
        opts.append(a)
    if L is not None and any(L[k]%p for k in range(len(L)) if k%p>small):
        return
    def rec(s,dom,val,temp):
        if s==len(opts):
            yield dom,val,tuple(a[3] for a in temp)
            return
        for a in opts[s]:
            d,b,_,_=a
            if (val^b)&dom&d:continue
            t=temp+(a,)
            if mixed(p,D,s,t):
                yield from rec(s+1,dom|d,val|b,t)
    yield from rec(0,*prior,())

samples={
11:[1,28,168,756,5810,39732,190778,711168,2227911,5884760,12648986,
    21394296,27798876,27104392,19130100,9137296,2611455,525420,462700,
    436660,185682,26244,3794,11088,7385,2016,210,0,0],
13:[1,28,0,0,8610,75600,354214,1177040,3104619,6854400,13022954,21472752,
    30178925,34578208,30231060,18203472,5923827,33180,99260,1428560,1400952,
    617264,117670,672,665,1960,378,0,1],
15:[0,28,0,0,2800,29820,217196,1004204,3068646,6906620,12919536,21447468,
    30415385,33693660,26723400,13680772,3567200,25368,3248,212100,85806,
    1400,812,3360,770,0,0,0,1]}
for D in (9,11,13,15):
    print("D",D,"C5 local table counts",[len(options(5,D,s)) for s in range(4)],
          "C7 tables",len(options(7,D,0)),flush=True)
    if D in samples:
        L=samples[D]
        aa=list(assignments(5,D,L))
        bb=list(assignments(7,D,L))
        h=sum(not ((x^y)&d&e) for d,x,_ in aa for e,y,_ in bb)
        print("  preceding shell witness: C5,C7,joint assignments",len(aa),len(bb),h,
              flush=True)
    if D>13:continue
    opt7=list(assignments(7,D))
    # Identical shell residue tuples describe ONE joint lattice coset of
    # radial Newton coefficients modulo 5 and 7. Count their multiplicities.
    sigs=Counter()
    n5=nj=0
    pinnedvals=set()
    for d,x,s5 in assignments(5,D):
        n5+=1
        for e,y,s7 in opt7:
            if (x^y)&d&e:continue
            nj+=1
            sigs[s5,s7]+=1
            pinnedvals.add(x|y)
    print("  globally consistent C5 assignments",n5,"joint assignments",nj,
          "distinct pin patterns",len(pinnedvals),"distinct Newton cosets",len(sigs),
          "multiplicities",dict(sorted(Counter(sigs.values()).items())),flush=True)
```
