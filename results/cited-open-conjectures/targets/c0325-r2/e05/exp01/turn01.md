```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="f4_shared_C_"))
source = r'''
from itertools import combinations, product, permutations
from collections import Counter
from functools import reduce
from math import gcd

def prim(v):
    d = reduce(gcd, v, 0)
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)

C = [(1,0,0,0),(0,1,0,0),(1,-1,0,0),(1,1,0,0)]
roots = set()
for v in product((-1,0,1), repeat=4):
    if sum(bool(x) for x in v) in (1,2,4):
        roots.add(prim(v))
N = C + sorted(roots-set(C))
assert len(N) == 24
def mask(I):
    return sum(1 << i for i in I)
def inds(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def det(M):
    if len(M)==1: return M[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in M[1:]])
               for j,x in enumerate(M[0]) if x)
def independent(I):
    return any(det([[N[i][j] for j in J] for i in I])
               for J in combinations(range(4),len(I)))

def flats():
    ind = {r:{mask(I) for I in combinations(range(24),r) if independent(I)}
           for r in (2,3,4)}
    out = {1:{1<<i for i in range(24)},4:{(1<<24)-1}}
    for r in (2,3):
        out[r] = {sum(1<<j for j in range(24) if (b|(1<<j)) not in ind[r+1])
                  for b in ind[r]}
    return out

def signed2(p):
    for swap in (False,True):
        a,b = p[::-1] if swap else p
        for sa,sb in product((-1,1),repeat=2):
            yield (sa*a,sb*b)
def maps():
    G=set()
    for a,b,h in product(range(8),range(8),range(2)):
        p=[]
        for v in N:
            x,y,z,w=v
            if h: x,y,z,w=x+y,x-y,z+w,z-w
            n=prim(tuple(list(signed2((x,y)))[a])+tuple(list(signed2((z,w)))[b]))
            p.append(N.index(n))
        G.add(tuple(p))
    assert all(set(p[:4])==set(range(4)) for p in G)
    return sorted(G)

def catalogue():
    F=flats()
    G=maps()
    private=[prim(n[2:]) for n in N[4:]]
    fibers=[mask(i for i in range(4,24) if private[i-4]==v)
            for v in sorted(set(private))]
    # A full transversal uses two independent common forms, so equal
    # private directions cannot be split between the two remaining blocks.
    freeflats=[f for fs in F.values() for f in fs if not f&15 and f.bit_count()>=2]
    seen=set()
    seeds=[]
    totals=Counter()
    for I in combinations(range(4,24),8):
        s=mask(I)
        if s in seen: continue
        orb={mask(p[i] for i in I) for p in G}
        seen.update(orb)
        totals['all_orbits']+=1
        chunks=[f&s for f in fibers if f&s]
        checks={f&s for f in freeflats if (f&s).bit_count()>=2}
        good=[]
        for j in range(1,1<<len(chunks),2):
            A=sum(chunks[k] for k in inds(j))
            B=s^A
            if not B: continue
            if all((q&A).bit_count()==1 or (q&B).bit_count()==1 for q in checks):
                good.append((A,B))
        if not good: continue
        for A,B in good:
            # Independent check of all transversals and all restricted flats.
            blocks=(1,14,A,B)
            assert all(det([list(N[i]) for i in T]) for T in product(*map(inds,blocks)))
            restrictions={f&(15|s) for fs in F.values() for f in fs}
            assert all(any((q&b).bit_count()==1 for b in blocks) for q in restrictions if q)
        hard=any(all(sum(bool(f&b) for f in fibers)>1 for b in ab) for ab in good)
        sizes=tuple(sorted(b.bit_count() for b in good[0]))
        totals['nice_labeled',sizes]+=len(orb)
        totals['nice_orbits',sizes]+=1
        totals['hard_orbits',sizes]+=int(hard)
        totals['hard_labeled',sizes]+=int(hard)*len(orb)
        seeds.append((s,good,len(orb),hard))
    assert len(seen)==125970
    return seeds,totals,F,G
'''
(work/"seedlib.py").write_text(source)
import sys, pickle
sys.path.insert(0,str(work))
import seedlib as L
seeds,totals,F,G=L.catalogue()
(work/"catalogue.pkl").write_bytes(pickle.dumps((seeds,totals,F,G)))
print("WORK",work)
print("normals",list(enumerate(L.N)))
print("ambient flat counts",{r:len(fs) for r,fs in F.items()},"symmetries",len(G))
print("seed counts",dict(totals))
print("hard reps (private mask, partitions, orbit size)",
      [(s,ab,n) for s,ab,n,h in seeds if h])
```
