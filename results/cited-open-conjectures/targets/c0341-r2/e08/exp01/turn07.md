```python
import itertools as it
import math
from collections import Counter
import networkx as nx
import numpy as np

E = sorted({tuple(sorted(e)) for e in
            [(i,(i+1)%5) for i in range(5)] + [(5,i) for i in range(1,5)] +
            [(6,i) for i in range(5)] + [(7,i) for i in (0,1,4,5)]})
G = nx.Graph(E)
cuts = np.array([[(s>>u ^ s>>v)&1 for u,v in E] for s in range(128)],dtype=int)
rows, const, bounds = [], [], []
hole_counts = Counter()
for n in range(3,9):
    for vs in it.combinations(range(8),n):
        g = G.subgraph(vs)
        if not (all(d==2 for _,d in g.degree()) and nx.is_connected(g)):
            continue
        hole_counts[n] += 1
        ids = [E.index(tuple(sorted(e))) for e in g.edges()]
        for f in range(1,1<<n):
            if f.bit_count()%2==0:
                continue
            row = [0]*18
            for j,i in enumerate(ids):
                row[i] = 1-2*((f>>j)&1)
            rows.append(row)
            const.append(f.bit_count()-1)
for i in range(18):
    for sign in (1,-1):
        a = [0]*18
        a[i] = sign
        rows.append(a); const.append(int(sign<0))
A,b = np.array(rows),np.array(const)
heights = A@cuts.T + b[:,None]
print("holes",dict(hole_counts),"cycle inequalities",len(rows)-36,
      "number of degree-one cuts",len(cuts),flush=True)

# Degree-one extraction lemma. Write x as a nonnegative combination of cuts
# of total mass L, with integral x and even coordinate sum around each cycle.
# On a hole with forbidden odd word f, slack is (dist(x,f)-L)/2;
# the cut height is (Hamming_distance(c,f)-1)/2. Both are integers.
# Positive-support cuts cannot violate tight rows; on 3,4-holes all heights
# are at most 1. On a 5-hole the only possible obstruction is slack 1 and
# the single even word c=complement(f) of height 2.
words = [f for f in range(32) if f.bit_count()%2]
near = nx.Graph()
near.add_nodes_from(words)
near.add_edges_from((f,g) for f,g in it.combinations(words,2) if (f^g).bit_count()==2)
# Two slack-one forbidden words satisfy L*dist(f,g)<=2*(L+2), hence
# dist<=2 for L>=3. For each clique verify all diagonal/off-diagonal heights.
cliques = list(nx.enumerate_all_cliques(near))
for fs in cliques:
    H = [[(((31^f)^g).bit_count()-1)//2 for f in fs] for g in fs]
    assert all(H[i][j]==1+(i==j) for i in range(len(fs)) for j in range(len(fs)))
    assert all(sum(col)==len(fs)+1 for col in zip(*H))
r = max(map(len,cliques))
from fractions import Fraction
bad_mass = hole_counts[5]*Fraction(r,r+1)
print("near-forbidden clique counts",dict(sorted(Counter(map(len,cliques)).items())),
      "total possibly blocked positive cut mass <=",str(bad_mass),flush=True)
assert bad_mass<4

# Thus we may peel single cuts down to degree 3, allowing odd coordinates.
# Among any nine peeled cuts some even subfamily sums to zero over F_2:
# the 8-bit columns are (1,seven independent vertex-membership bits).
# Subtracting these cuts together restores even edge coordinates and leaves
# odd degree at least L-8. For L>=13 this never takes us below degree 5.
def reduction(L,x,rng):
    orig=x.copy()
    basis={}
    ss=[]
    for j in range(9):
        deg=L-j
        assert deg>=4
        slack=A@x+b*deg
        good=np.flatnonzero(np.all(slack[:,None]>=heights,axis=0))
        assert len(good)
        # Prefer linearly independent columns to exercise longer reductions.
        good=rng.permutation(good)
        for s in good:
            s=int(s)
            v=s|128; comb=1<<j
            while v and (h:=v.bit_length()-1) in basis:
                a,c=basis[h]; v^=a; comb^=c
            if v: break
        ss.append(s)
        if v:
            basis[v.bit_length()-1]=(v,comb)
            x=x-cuts[s]
            continue
        sub=[s for t,s in enumerate(ss) if comb>>t&1]
        z=orig-cuts[sub].sum(axis=0)
        deg=L-len(sub)
        assert 2<=len(sub)<=8 and len(sub)%2==0 and not (z%2).any()
        assert (A@z+b*deg>=0).all() and deg>=5
        return deg,z,sub
    raise AssertionError("nine independent columns in dimension eight")

def random_metric(L,rng,extreme):
    n=16
    dist=np.full((n,n),1000,dtype=int); np.fill_diagonal(dist,0)
    d=np.zeros(18,dtype=int)
    def edge(a,b,w):
        nonlocal dist
        path=dist[:,a,None]+w+dist[None,b,:]
        dist=np.minimum(dist,np.minimum(path,path.T))
    for i in rng.permutation(18):
        u,v=E[i]
        lo=max(0,(L-int(dist[2*u,2*v+1])+1)//2)
        hi=min(L//2,int(dist[2*u,2*v])//2)
        assert lo<=hi
        d[i]=(lo,hi)[int(rng.integers(2))] if extreme else rng.integers(lo,hi+1)
        for j in range(2):
            edge(2*u+j,2*v+j,2*d[i])
            edge(2*u+j,2*v+(1-j),L-2*d[i])
    assert (A@(2*d)+b*L>=0).all()
    return d

# Obtain actual unscaled base palettes by finite-domain propagation.
cache={}
def base_coloring(L,d):
    k=(L-3)//2
    if k not in cache:
        p=[sum(1<<j for j in s) for s in it.combinations(range(2*k+1),k)]
        ok=[[sum(1<<j for j,y in enumerate(p) if v-1<=k-(x&y).bit_count()<=v)
             for x in p] for v in range(k+2)]
        cache[k]=p,ok
    p,ok=cache[k]
    adj=[[] for _ in range(8)]
    for (u,v),z in zip(E,d):
        adj[u].append((v,z));adj[v].append((u,z))
    def solve(dom,un):
        if not un:return [p[m.bit_length()-1] for m in dom]
        u=min(un,key=lambda i:dom[i].bit_count())
        m=dom[u]
        while m:
            t=m&-m;m-=t
            a=dom.copy();a[u]=t
            for v,z in adj[u]: a[v]&=ok[z][t.bit_length()-1]
            if all(a):
                ans=solve(a,un-{u})
                if ans is not None:return ans
        return None
    ans=solve([1]+[(1<<len(p))-1]*7,set(range(8)))
    assert ans is not None
    return ans

def take(x,n):
    out=0
    for _ in range(n):
        t=x&-x;assert t;x^=t;out|=t
    return out

# Check an explicit scaled coloring of BOTH paths of every edge, not just
# a feasible LP or a successful cut subtraction.
def verify_paths(L,d,p):
    k=(L-3)//2; size=2*k; full=(1<<(4*k+2))-1
    assert all(x.bit_count()==size and not x&~full for x in p)
    def even(x,y,h):
        for _ in range(h):
            n=min(2,(x&~y).bit_count())
            z=(x^take(x&~y,n))|take(y&~x,n)
            middle=take(full&~(x|z),size)
            assert not x&middle and not z&middle and z.bit_count()==size
            x=z
        assert x==y
    for (u,v),a in zip(E,d):
        x,y=p[u],p[v];a=int(a)
        even(x,y,a)
        z=(x&~y)|take(full&~(x|y),size-(x&~y).bit_count())
        even(x,z,(L-2*a-1)//2)
        assert not z&y

rng=np.random.default_rng(20261203)
cnt=Counter(); base=Counter()
for k in range(5,18):
    L=2*k+3; single_irred=0
    for sample in range(96):
        d=random_metric(L,rng,sample%3==0)
        x=2*d
        single_irred+=not np.any(np.all((A@x+b*L)[:,None]>=2*heights,axis=0))
        deg=L; removed=[]
        while deg>11:
            deg,x,sub=reduction(deg,x,rng)
            cnt[len(sub)]+=1;removed.extend(sub)
        base[deg]+=1
        p=base_coloring(deg,x//2)
        p=[sum(3<<(2*j) for j in range(deg-2) if (z>>j)&1) for z in p]
        shift=2*(deg-2)
        for s in removed:
            for v in range(8):p[v]|=1<<(shift+((s>>v)&1))
            shift+=2
        assert shift==2*(L-2)
        verify_paths(L,d,p)
    print("k",k,"explicit doubled colorings",96,"no doubled single cut",single_irred,flush=True)
print("composite reduction lengths",dict(sorted(cnt.items())),"base degrees",dict(sorted(base.items())))
```
