```python
from pathlib import Path
src = r'''
import itertools as it, collections, math
import networkx as nx

def trees():
    by = collections.defaultdict(list)
    by[1] = [((), (0,)), ((0,), ())]
    for n in range(2, 9):
        for g in nx.nonisomorphic_trees(n):
            if max(dict(g.degree()).values()) > 4 or n-1+sum(d==1 for _,d in g.degree()) > 9:
                continue
            c = nx.bipartite.color(g)
            for flip in range(2):
                left = sorted(v for v in g if c[v]^flip)
                right = sorted(set(g)-set(left))
                if flip and len(left)==len(right) and any(
                    all(c[v]!=c[p[v]] for v in g)
                    for p in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()
                ):
                    continue
                rows = tuple(sum(1<<j for j,y in enumerate(right) if g.has_edge(x,y)) for x in left)
                by[n].append((rows,tuple(right)))
    return by

def shapes():
    by=trees()
    types=[(n,i,r,len(ys)) for n in sorted(by) for i,(r,ys) in enumerate(by[n])]
    for cs in it.combinations_with_replacement(types,3):
        if sum(c[0] for c in cs)!=14 or sum(len(c[2]) for c in cs)!=7: continue
        off=0; rows=[]
        for n,i,r,s in cs:
            rows.extend(z<<off for z in r); off+=s
        # Rows are Y tails, columns X heads.
        H=[(7+i,j) for i,z in enumerate(rows) for j in range(7) if z>>j&1]
        assert len(H)==11 and off==7
        yield tuple(c[0] for c in cs),tuple(H)

def ranges(H):
    # l=|L|. The 11-l vertices of R other than the head are nonneighbors
    # of the tail; the l-1 vertices of L other than the tail are nonpredecessors.
    lo=[2]*11; hi=[10]*11
    groups=[[i for i,(u,v) in enumerate(H) if w in (u,v)] for w in range(14)]
    while True:
        old=(lo[:],hi[:])
        for w,es in enumerate(groups):
            cap=8 if len(es)==1 else 9
            for i in es:
                if w<7:
                    hi[i]=min(hi[i],1+cap-sum(lo[j]-1 for j in es if i!=j))
                else:
                    lo[i]=max(lo[i],11-cap+sum(11-hi[j] for j in es if i!=j))
        if any(a>b for a,b in zip(lo,hi)): return None
        if old==(lo,hi): return tuple(zip(lo,hi))

def interfaces():
    # Build from a marked 3-matching. For orbit sizes canonicalize
    # the four edges by permuting their positions, renaming endpoints by first use.
    def key(es):
        def ren(z):
            d={}; return tuple(d.setdefault(v,len(d)) for v in z)
        return min((ren([a for a,b in p]),ren([b for a,b in p])) for p in it.permutations(es))
    base=[(0,0),(1,1),(2,2)]
    ks=sorted({key(base+[(a,b)]) for a,b in it.product(range(7),repeat=2) if (a,b) not in base})
    result=[]
    for aa,bb in ks:
        es=tuple(zip(aa,bb)); k=max(aa)+1; l=max(bb)+1
        aut=sum({(p[a],q[b]) for a,b in es}==set(es)
                for p in it.permutations(range(k)) for q in it.permutations(range(l)))
        result.append((es,math.perm(7,k)*math.perm(7,l)//aut))
    return result
'''
path=Path("experiment_h11_t4_6b25661c.py")
if path.exists():
    assert path.read_text()==src
else:
    path.write_text(src)
exec(src)
s=list(shapes())
print("interfaces (local X,Y indices), labelled multiplicities:",interfaces())
print("shapes before interval test:",collections.Counter(k for k,H in s))
print("shapes after interval test:",collections.Counter(k for k,H in s if ranges(H)))
print("range widths:",collections.Counter(b-a for k,H in s for a,b in (ranges(H) or ())))
print("networkx",nx.__version__,"module",path.resolve())
```
