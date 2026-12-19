```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import perm
from pysat.solvers import Solver
from pysat.card import CardEnc

cells = ((0,1,2,6),(2,3,7),(3,4,5,7),(5,6,7),
         (2,6,7),(5,6,9),(5,9,10),(0,6,11))
path = {(i,i+1) for i in range(5)}
modes = list(product('C01', repeat=2))
W = [w for w in product(range(4), repeat=6)
     if tuple(dict.fromkeys(w)) == tuple(range(len(set(w))))]
assert len(W) == 187

def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

def neighbors(fs):
    E = edges(fs)
    return {v:tuple(sorted(b if v==a else a for a,b in E if v in (a,b)))
            for v in sorted(set().union(*fs))}

def frame(mode,rev=0):
    fs = []
    for i,f in enumerate(cells):
        if len(f)==3:
            fs.append(f)
            continue
        k = mode[int(i!=0)]
        if k=='C':
            fs.extend((u,v,12 if i==0 else 14) for u,v in zip(f,f[1:]+f[:1]))
        else:
            t=int(k)
            a,b,c,d=f[t:]+f[:t]
            fs.extend(((a,b,c),(a,c,d)))
    return tuple(tuple(5-v if rev and v<6 else v for v in f) for f in fs)

def mask(c,nb):
    s=0
    for u in nb:
        s |= 1<<c[u]
    return s

# Count a positive subfamily EXACTLY: proper bare maps satisfying the
# open stars. Such a map survives arbitrarily many iterated triangular
# face guard insertions, by assigning each guard the missing fourth color.
# This is a sufficient certificate only, never a zero test for the conjecture.
@lru_cache(None)
def profiles(i,r,h):
    fs=frame(modes[i],r)
    N=neighbors(fs)
    c=dict(enumerate(W[h]))
    if any(c[a]==c[b] for a,b in edges(fs) if b<6):
        return {}
    off=set(N)-set(c)
    order=[]
    seen=set(c)
    while off:
        v=max(off,key=lambda x:(len(seen.intersection(N[x])),len(N[x]),-x))
        off.remove(v)
        seen.add(v)
        order.append(v)
    out={}
    def rec(k):
        if k==len(order):
            if any(mask(c,N[v]).bit_count()<min(3,len(N[v])) for v in order):
                return
            m=tuple(mask(c,N[v]) for v in range(6))
            if m in out:
                out[m][0]+=1
            else:
                out[m]=[1,tuple(c[v] for v in sorted(order))]
            return
        v=order[k]
        used={c[u] for u in N[v] if u in c}
        for a in range(4):
            if a not in used:
                c[v]=a
                rec(k+1)
        c.pop(v,None)
    rec(0)
    return out

pairs=[]
supports=[]
maximum=0
minimum=None
for i in range(9):
    for j in range(i,9):
        for r in (0,1):
            fa,fb=frame(modes[i]),frame(modes[j],r)
            if {e for e in edges(fa)&edges(fb) if e[1]<6}!=path:
                continue
            na,nb=neighbors(fa),neighbors(fb)
            t=tuple(min(3,len(na[v])+len(nb[v])-(1 if v in (0,5) else 2))
                    for v in range(6))
            counts={}
            first=None
            for h,w in enumerate(W):
                z=0
                for a,(ma,wa) in profiles(i,0,h).items():
                    for b,(mb,wb) in profiles(j,r,h).items():
                        if all((a[k]|b[k]).bit_count()>=t[k] for k in range(6)):
                            z+=ma*mb
                            if first is None:
                                first=w,wa,wb
                if z:
                    counts[h]=z
            assert counts
            total=sum(z*perm(4,len(set(W[h]))) for h,z in counts.items())
            pairs.append((i,j,r))
            supports.append(set(counts))
            maximum=max(maximum,total)
            if minimum is None or total<minimum[0]:
                minimum=(total,len(counts),i,j,r,first,counts)
assert len(pairs)==70

# Independently verify the narrowest positive count by enumerating proper
# maps of the unsplit graph; do not use boundary masks or orbit weights.
def direct(fa,fb):
    fs=fa+tuple(tuple(v if v<6 else v+32 for v in f) for f in fb)
    N=neighbors(fs)
    c={}
    def rec():
        if len(c)==len(N):
            return int(all(len({c[u] for u in nb})>=min(3,len(nb))
                           for nb in N.values()))
        v=max((x for x in N if x not in c),key=lambda x:(
            len({c[u] for u in N[x] if u in c}),len(N[x]),-x))
        forbidden={c[u] for u in N[v] if u in c}
        total=0
        for a in range(4):
            if a not in forbidden:
                c[v]=a
                total+=rec()
                del c[v]
        return total
    return rec()

total,nw,i,j,r,wit,counts=minimum
assert direct(frame(modes[i]),frame(modes[j],r))==total
print("Proper AND open-star-valid labeled maps: minimum/maximum over 70 cores:",
      total,maximum,"minimum at",modes[i],modes[j],"reverse",r,
      "path-word orbit counts for fixed representatives:",
      {''.join(map(str,W[h])):z for h,z in counts.items()},
      "sample (path, left off-path, oriented right off-path), each in label order:",wit)

# Minimum number of canonical path words sufficient to provide at least
# one all-guards witness for every admissible bare core pair.
U=sorted(set.union(*supports))
index={h:i+1 for i,h in enumerate(U)}
clauses=[[index[h] for h in s] for s in supports]
for k in range(1,len(U)+1):
    bound=CardEnc.atmost(list(index.values()),bound=k,top_id=len(U))
    with Solver(name='g3',bootstrap_with=clauses+bound.clauses) as sol:
        if sol.solve():
            model=set(sol.get_model())
            cover=[h for h in U if index[h] in model]
            assert len(cover)==k and all(set(cover)&s for s in supports)
            print("Minimum global path-word cover:",k,
                  [(''.join(map(str,W[h])),sum(h in s for s in supports)) for h in cover])
            break

# Resolve the stubborn outer return tail by comparing actual unrestricted
# colorings, not proper ones. Root edge (a,b)=(0,1). The old cap is one
# ear (a,b,x); the target adds (a,x,y), with independent face guards.
# Compare all exterior neighbor-color masks at a,b simultaneously. The
# exterior is not otherwise modified, so fixing the endpoint colors is
# sufficient to transfer the witness, even if a,b have common neighbors.
def guarded(fs,sel):
    q=max(max(t) for t in fs)+1
    return tuple(t for j,f in enumerate(fs) for t in
                 ([(a,b,q+j) for a,b in combinations(f,2)] if sel>>j&1 else [f]))

def local_table(fs):
    N=neighbors(fs)
    off=sorted(set(N)-{0,1})
    out=set()
    for c0,c1 in product(range(4),repeat=2):
        vec=set()
        for z in product(range(4),repeat=len(off)):
            c={0:c0,1:c1,**dict(zip(off,z))}
            if all(mask(c,N[v]).bit_count()>=min(3,len(N[v])) for v in off):
                vec.add((mask(c,N[0]),mask(c,N[1])))
        for x,y in product(range(16),repeat=2):
            # Each cap endpoint has degree >=2. If its exterior mask is
            # nonempty it has at least one further neighbor, hence needs 3.
            a=min(3,len(N[0])+bool(x))
            b=min(3,len(N[1])+bool(y))
            if any((u|x).bit_count()>=a and (v|y).bit_count()>=b for u,v in vec):
                out.add((c0,c1,x,y))
    return out

ear=((0,1,2),)
tail=ear+((0,2,3),)
old=local_table(ear)
for fs in (ear,tail):
    for sel in range(1<<len(fs)):
        new=local_table(guarded(fs,sel))
        print("Rooted cap faces",fs,"guard mask",sel,
              "of 4096 endpoint-color/exterior-mask contexts: ear passes",len(old),
              "target passes",len(new),"lost",len(old-new),"gained",len(new-old))
        assert old<=new
print("Therefore replace the recorded tail (5,6,9),(5,9,10) by (5,6,9),"
      " and (0,6,11) by its plain ear, dropping any guards of these three faces."
      " Every coloring of the smaller gluing extends after local recoloring."
      " This strict reduction is independent of the partner, orientation, and"
      " guards elsewhere, and applies to all 36 recorded variants.")
```
