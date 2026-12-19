```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# A duplicate chord is forbidden in the TARGET. In a smaller comparison
# cap, it can instead be a separator: cut both disks there and color the
# pieces separately. Demand a guarded cap face on each cap side of the
# cut. Its endpoint colors are then distinct in both pieces, so a color
# permutation glues them. For duplicate 05 with a nonempty return sector,
# add a degree-two ear at 05 in that sector alone to force distinctness.
# A cut vertex must be supplied by the target half, not by a proxy star.
path = {(i,i+1) for i in range(5)}
cells = ((0,1,2,6),(2,3,7),(3,4,5,7),(5,6,7),
         (2,6,7),(5,6,9),(5,9,10),(0,6,11))
centers = (12,13,14,8,15,16,17,18)

def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

@lru_cache(None)
def triang(r):
    if len(r)<3:
        return ((),)
    return tuple(a+b+((r[0],r[j],r[-1]),) for j in range(1,len(r)-1)
                 for a in triang(r[:j+1]) for b in triang(r[j:]))

W = [w for w in product(range(4),repeat=6)
     if tuple(dict.fromkeys(w))==tuple(range(len(set(w))))]
assert len(W)==187
cols = np.left_shift(np.uint8(1),np.array(W,np.uint8))
pc = np.array([i.bit_count() for i in range(16)],np.uint8)
shifts = 4*np.arange(6,dtype=np.uint32)
starbit = 1<<np.arange(6,dtype=np.uint8)

def layout(a,b,g):
    bare,guard,actual = [],[],[]
    for i,f in enumerate(cells):
        if len(f)==4:
            mode = a if i==0 else b
            if mode!='C':
                k=int(mode)
                x,y,z,t=f[k:]+f[:k]
                ff=[(x,y,z),(x,z,t)]
            else:
                ff=[(x,y,centers[i]) for x,y in zip(f,f[1:]+f[:1])]
            bare.extend(ff)
            actual.extend(ff)
        else:
            bare.append(f)
            if i in g:
                guard.append(f)
                actual.extend((x,y,centers[i]) for x,y in combinations(f,2))
            else:
                actual.append(f)
    return bare,guard,actual

def normals(bare,guard):
    E=edges(bare)
    V=sorted(set.union(*(set(f) for f in bare)))
    N={v:sorted(b if a==v else a for a,b in E if v in (a,b)) for v in V}
    off=V[6:]
    ids=np.arange(4**len(off),dtype=np.uint32)
    col={v:(1<<((ids>>(2*k))&3).astype(np.uint8)) for k,v in enumerate(off)}
    zero=np.zeros(len(ids),np.uint8)
    base={v:reduce(or_,(col[u] for u in N[v] if u>=6),zero) for v in V}
    fixed={v:[u for u in N[v] if u<6] for v in V}
    touched=set().union(*guard)
    vec=[]
    owner=[]
    for h,w in enumerate(W):
        C=dict(col)
        C.update({v:np.uint8(1<<w[v]) for v in range(6)})
        good=np.ones(len(ids),bool)
        for f in guard:
            good &= pc[reduce(or_,(C[u] for u in f))]==3
        masks={v:base[v] | reduce(or_,(C[u] for u in fixed[v]),np.uint8(0)) for v in V}
        for v in off:
            if v not in touched:
                good &= pc[masks[v]]>=min(3,len(N[v]))
        if not good.any():
            continue
        # A touched corner can be given three colors simultaneously with
        # all other touched corners, by coloring each guard fourth. 15
        # here is a saturation sentinel, not an asserted exact color set.
        packed=reduce(or_,((np.full(good.sum(),15,np.uint32) if v in touched
                             else masks[v][good].astype(np.uint32))<<shifts[v]
                            for v in range(6)))
        x=np.unique(packed)
        front=[]
        while len(x):
            m=x[-1]
            front.append(m)
            x=x[(x&m)!=x]
        vec.extend(front)
        owner.extend([h]*len(front))
    return ((np.array(vec,np.uint32)[:,None]>>shifts)&15).astype(np.uint8),np.array(owner)

def packed_words(mask):
    return int.from_bytes(np.packbits(mask,bitorder='little').tobytes(),'little')

hexes=triang(tuple(range(6)))
patterns=set()
caps=[]
for F in hexes:
    E=edges(F)
    ds=sorted(E-path)
    for k in range(len(ds)+1):
        patterns.update(frozenset(s) for s in combinations(ds,k))
    for g in range(16):
        guarded=[f for k,f in enumerate(F) if g>>k&1]
        support=sum(1<<h for h,w in enumerate(W)
                    if all(len({w[u] for u in f})==3 for f in guarded))
        touched=sum(1<<i for i in set().union(*guarded))
        unguarded_edges=edges([f for k,f in enumerate(F) if not g>>k&1])
        caps.append((g.bit_count(),F,g,E,support,touched,unguarded_edges))
caps.sort(key=lambda c:(c[0],c[1],c[2]))
patterns=sorted(patterns,key=lambda x:(len(x),sorted(x)))
assert len(patterns)==90 and len(caps)==224

def partner_masks(d):
    m=np.zeros((len(W),6),np.uint8)
    for a,b in d:
        m[:,a] |= cols[:,b]
        m[:,b] |= cols[:,a]
    return m

pm={d:partner_masks(d) for d in patterns}
def supplies(vec,owner,d):
    can=np.zeros((len(W),64),bool)
    masks=vec | pm[d][owner]
    good=(pc[masks]>=3).astype(np.uint8) @ starbit
    can[owner,good]=True
    for bit in starbit:
        j=np.arange(64)
        j=j[(j&bit)==0]
        can[:,j] |= can[:,j|bit]
    return [packed_words(x) for x in can.T]

def independent_examples(actual,F):
    E=edges(actual)
    V=sorted(set.union(*(set(f) for f in actual)))
    N={v:[b if a==v else a for a,b in E if v in (a,b)] for v in V}
    def X(v,c):
        return 1+4*v+c
    out=[]
    with Solver(name='g3') as sol:
        for v in V:
            sol.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-X(v,a),-X(v,b)])
            for A in combinations(range(4),(3 if v<6 else min(3,len(N[v])))-1):
                sol.add_clause([X(u,c) for u in N[v] for c in range(4) if c not in A])
        for w in W:
            if not all(len({w[x] for x in f})==3 for f in F):
                continue
            assert sol.solve(assumptions=[X(i,c) for i,c in enumerate(w)])
            pos=set(sol.get_model())
            z={v:next(c for c in range(4) if X(v,c) in pos) for v in V}
            assert all(len({z[u] for u in N[v]})>=(3 if v<6 else min(3,len(N[v]))) for v in V)
            out.append((''.join(map(str,w)),''.join(str(z[v]) for v in V[6:])))
    return V[6:],out

tot=Counter()
uniform=[]
uncovered=Counter()
for a,b in product('C01',repeat=2):
    for g in ((1,3),(4,7),(5,6),()):
        key=(a,b,g)
        bare,guard,actual=layout(*key)
        target=edges(actual)
        vec,owner=normals(bare,guard)
        cost=len(set.union(*(set(f) for f in actual)))-6
        assert cost>4
        allcaps=set(range(len(caps)))
        row=Counter()
        for d in patterns:
            if d & target:
                continue
            can=supplies(vec,owner,d)
            good=[]
            for j,(price,F,mask,E,supp,touch,unguarded_edges) in enumerate(caps):
                # If any incident cap face at a duplicate chord is
                # unguarded, do not claim independent pieces align.
                if unguarded_edges & d:
                    continue
                need=touch
                # An unguarded vertex whose cap neighbors already occur
                # in the actual union inherits its entire proxy star.
                for u,v in E-target-d:
                    need |= (1<<u)|(1<<v)
                if supp & ~can[need]:
                    continue
                good.append(j)
            allcaps.intersection_update(good)
            row['admissible']+=1
            if good:
                row['strict_reductions']+=1
                row['no_duplicate_needed']+=any(not caps[j][3]&d for j in good)
            else:
                uncovered[len(d)]+=1
        tot.update(row)
        if allcaps:
            j=min(allcaps)
            uniform.append((key,caps[j][:3]))
        if row['admissible']==row['strict_reductions']:
            tot['layouts_reduced_for_all_patterns']+=1
        if key==('C','C',(1,3)):
            chosen=((0,1,2),(3,4,5),(2,3,5),(0,2,5))
            cert=independent_examples(actual,chosen)
            print("Recorded pocket: rows",dict(row),"uniform cap choices",len(allcaps),
                  "certificate: off-path order and (proper cap word, pocket extension)",cert,
                  flush=True)
        print(key,"patterns/reduced/no duplicate needed",row['admissible'],
              row['strict_reductions'],row['no_duplicate_needed'],
              "uniform cap choices",len(allcaps),flush=True)
print("Totals:",dict(tot),"unreduced by chord count:",sorted(uncovered.items()))
print("Layouts with a single cap usable for every admissible partner pattern:",
      len(uniform),"; example cheapest uniform cap:",uniform[:1])
```
