```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import and_
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Transfer test for arbitrary partners of the recorded pocket and its 35
# variants. A smaller guarded cap is a valid replacement if every word it
# forces lets the pocket meet all six stars, using at most the colors from
# the partner's KNOWN path-to-path edges. No other partner help is assumed.
P = {(i,i+1) for i in range(5)}
def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

@lru_cache(None)
def triang(r):
    if len(r)<3:
        return ((),)
    return tuple(a+b+((r[0],r[j],r[-1]),) for j in range(1,len(r)-1)
                 for a in triang(r[:j+1]) for b in triang(r[j:]))

@lru_cache(None)
def words(n):
    if n==0:
        return ((),)
    return tuple(w+(i,) for w in words(n-1)
                 for i in range(min(4,max(w,default=-1)+2)))
W = words(6)
assert len(W)==187

def catalog(p):
    rim=tuple(range(p))
    yield from triang(rim)
    # These are precisely the labeled p-gon disks with one interior
    # vertex: choose its cyclic link and triangulate the remaining pockets.
    for k in range(3,p+1):
        for ring in combinations(rim,k):
            pairs=list(zip(ring,ring[1:]+ring[:1]))
            fan=tuple((a,b,p) for a,b in pairs)
            choices=[triang(tuple((a+i)%p for i in range((b-a)%p+1))) for a,b in pairs]
            for pieces in product(*choices):
                yield fan+sum(pieces,())

@lru_cache(None)
def bits(n):
    ww=words(n)
    C=np.array(ww,np.uint8)
    def pack(a):
        return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')
    neq={(i,j):pack(C[:,i]!=C[:,j]) for i,j in combinations(range(n),2)}
    cuts=[k for k in range(len(ww)) if not k or ww[k][:6]!=ww[k-1][:6]]+[len(ww)]
    slices=[((1<<(b-a))-1)<<a for a,b in zip(cuts,cuts[1:])]
    assert [ww[i][:6] for i in cuts[:-1]]==list(W)
    return neq,slices

def capdata(fs):
    E=edges(fs)
    n=1+max(max(f) for f in fs)
    neq,slices=bits(n)
    maps=reduce(and_,(neq[e] for e in E))
    supp=sum(1<<j for j,s in enumerate(slices) if maps&s)
    assert supp
    # Guard the smallest set of triangular faces which covers every edge.
    # This forces exactly proper core maps. Giving each guard its missing
    # color then satisfies all cap vertices, including path vertices.
    nums={e:1<<i for i,e in enumerate(sorted(E))}
    fm=[sum(nums[e] for e in edges([f])) for f in fs]
    full=(1<<len(E))-1
    cov=[0]
    for f in fm:
        cov += [x|f for x in cov]
    g=min((m for m,x in enumerate(cov) if x==full),key=lambda m:(m.bit_count(),m))
    ch=frozenset(e for e in E-P if e[1]<6)
    return ch,supp,n-6+g.bit_count(),g

# Every partner chord set is a subset of some triangulated closed hexagon,
# possibly including 05, since 0,...,5 occur in that order on its boundary.
patterns=set()
for fs in triang(tuple(range(6))):
    ds=sorted(edges(fs)-P)
    for k in range(len(ds)+1):
        patterns.update(frozenset(z) for z in combinations(ds,k))
patterns=sorted(patterns,key=lambda x:(len(x),sorted(x)))

caps={}
geoms=Counter()
for p in (6,7,8):
    for fs in catalog(p):
        ch,s,cost,g=capdata(fs)
        key=(p,ch,s)
        if key not in caps or cost<caps[key][0]:
            caps[key]=(cost,g,fs)
        geoms[p]+=1
print("Caps before compression:",dict(geoms),"types:",len(caps),
      "abstract partner chord patterns:",len(patterns),flush=True)

cells=((0,1,2,6),(2,3,7),(3,4,5,7),(5,6,7),
       (2,6,7),(5,6,9),(5,9,10),(0,6,11))
centers=(12,13,14,8,15,16,17,18)
def half(a,b,guards):
    fs=[]
    for i,f in enumerate(cells):
        if len(f)==4:
            mode=a if i==0 else b
            if mode!='C':
                j=int(mode)
                x,y,z,t=f[j:]+f[:j]
                fs.extend(((x,y,z),(x,z,t)))
                continue
        elif i not in guards:
            fs.append(f)
            continue
        fs.extend((x,y,centers[i]) for x,y in zip(f,f[1:]+f[:1]))
    return tuple(fs)

full=(1<<len(W))-1
poss={d:sorted([(v[0],p,s,v[1],v[2]) for (p,ch,s),v in caps.items() if not ch&d],
               key=lambda e:(e[0],e[1],e[2].bit_count())) for d in patterns}
def saturated(E,V,d):
    # A hypothetical partner contributes the given chords' endpoint colors.
    # They do not change any off-path star. Every admissible gluing has
    # threshold 3 at shared vertices (two degree-2 interior ears would
    # have a duplicate chord); asking for 3 is safe even without this fact.
    neighborhoods={v:sorted(b if a==v else a for a,b in E|set(d) if v in (a,b)) for v in V}
    def X(v,c):
        return 4*v+c+1
    out=0
    with Solver(name='g3') as sol:
        for v in V:
            sol.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-X(v,a),-X(v,b)])
            nb=neighborhoods[v]
            t=3 if v<6 else min(3,len(nb))
            for avoid in combinations(range(4),t-1):
                sol.add_clause([X(u,c) for u in nb for c in range(4) if c not in avoid])
        for h,w in enumerate(W):
            if sol.solve(assumptions=[X(i,c) for i,c in enumerate(w)]):
                out|=1<<h
    return out

tot=Counter()
record=[]
for a,b in product('C01',repeat=2):
    for guards in ((1,3),(4,7),(5,6),()):
        fs=half(a,b,guards)
        E=edges(fs)
        V=sorted(set.union(*(set(f) for f in fs)))
        recorded=(a,b,guards)==('C','C',(1,3))
        row=Counter()
        for d in patterns:
            if d&E:
                continue
            support=saturated(E,V,d)
            good=[x for x in poss[d] if not x[2]&~support]
            cheaper=[x for x in good if x[0]<len(V)-6]
            hexes=[x for x in good if x[1]==6]
            row['admissible_patterns']+=1
            row['transfer']+=bool(good)
            row['strictly_smaller_transfer']+=bool(cheaper)
            row['triangular_closure_for_2edge_return']+=bool(hexes)
            if recorded:
                record.append((sorted(d),support.bit_count(),cheaper[0] if cheaper else None,
                               hexes[0] if hexes else None))
        tot.update(row)
        tot['layouts']+=1
        tot['layouts_reduced_for_all_patterns']+=row['strictly_smaller_transfer']==row['admissible_patterns']
        if recorded:
            print("Recorded pocket results:",dict(row),flush=True)
            print("Chord-free partner: saturated orbit count / cheapest reducing cap / hex cap:",
                  record[0][1:],flush=True)
print("All 36 layouts:",dict(tot))
print("Recorded pocket: patterns with no smaller transfer:",
      [d for d,s,c,h in record if c is None])
print("Recorded pocket: hex-closure successes by partner chord count:",
      sorted(Counter(len(d) for d,s,c,h in record if h is not None).items()))
print("Certificate key: (new off-path vertex count, polygon rim size, word-support bitset,"
      " guard mask by face index, core triangles).")
```
