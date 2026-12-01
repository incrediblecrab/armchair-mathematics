```python
from array import array
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb
import networkx as nx

# For a global phase assignment phi, let A_phi consist of the full edges
# plus the single edges whose ends have equal phases. For any fixed chain
# of unphased flats, its last nonzero blocks before absorption partition
# the vertices. If these blocks are U, independent uniform phases give
# exactly m^sum(|U|-1) times the probability that every block in the chain
# is connected in A_phi as the number of valid lifts. This is also the
# average lift count for the pure-full arrangements on A_phi. Thus H*,
# and hence Gamma, average linearly. Seek common separators for ALL 1044
# possible compatible graphs: success covers missing edges without sampling.
R = 7
graphs = nx.graph_atlas_g()
N = [len(g) for g in graphs]
es = [list(combinations(range(n),2)) for n in range(R+1)]
M = [sum(1<<j for j,e in enumerate(es[len(g)]) if g.has_edge(*e)) for g in graphs]
C = [bool(n) and nx.is_connected(g) for n,g in zip(N,graphs)]
by = [[i for i,n in enumerate(N) if n==s] for s in range(R+1)]
idx = []
for n in range(R):
    ed = es[n]
    table = array("h",[-1])*(1<<len(ed))
    for g in by[n]:
        todo = [M[g]]
        table[M[g]] = g
        if n<2:
            continue
        swaps = []
        for p in ([1,0,*range(2,n)],[*range(1,n),0]):
            bits = [1<<ed.index(tuple(sorted((p[i],p[j])))) for i,j in ed]
            b = [0]*(1<<len(ed))
            if g==by[n][0]:
                for v in range(1,len(b)):
                    b[v] = b[v&(v-1)] | bits[(v&-v).bit_length()-1]
                swaps.append(b)
        if g==by[n][0]:
            moves = swaps
        for v in todo:
            for perm in moves:
                w = perm[v]
                if table[w]<0:
                    table[w]=g
                    todo.append(w)
    assert min(table)>=0
    idx.append(table)

# Kronecker coefficients in t=m-2 and x. Pure-full phase multiplicities
# are monomials in m. Their t coefficient l1 norm is their value at m=3.
# At m=3 there are <=70 atoms, <=70^7 maximal chains, <=2^7 subchains
# per maximal chain and kernel-product l1 norm <=2^7. No digit ambiguity.
base = 1<<104
m = base+2
x = base**R
K = [(-1)**j*sum(x**i for i in range(j+1)) for j in range(R+1)]
B = [(-x)**j for j in range(R+1)]
lower, parts = {}, {0:{():1}}

@cache
def rank(p):
    return sum(N[abs(i)]-(i<0) for i in p)

def sums(p,d):
    out = [0]*rank(p)
    for a,k in d.items():
        if a!=p:
            out[rank(a)] += k*inv(a)
    return out

@cache
def inv(p):
    if not p:
        return 1
    d = {():1}
    for i in p:
        f = defaultdict(int)
        for a,h in d.items():
            for b,k in lower[i].items():
                f[tuple(sorted(a+b))] += h*k
        d = f
    return -sum(s*K[rank(p)-j] for j,s in enumerate(sums(p,d)))

def unpack(h):
    rows = []
    for i in range(R):
        row = []
        for j in range(R):
            h,v = divmod(h+base//2,base)
            row.append(v-base//2)
        rows.append(row)
    assert h==0 and rows==rows[::-1]
    G=[]
    for i in range(4):
        G.append(tuple(rows[i][k]-sum(comb(6-2*j,i-j)*a[k]
                                      for j,a in enumerate(G)) for k in range(R)))
    return tuple(G)

Gtab={}
for n in range(1,R+1):
    S=(1<<n)-1
    subix=[[es[n].index(e) for e in combinations([i for i in range(n) if s>>i&1],2)]
           for s in range(S)]
    for g in by[n]:
        ind=[idx[s.bit_count()][sum(((M[g]>>i)&1)<<j for j,i in enumerate(ix))]
             for s,ix in enumerate(subix)]+[g]
        d=defaultdict(int)
        for s in range(1,S+1,2):
            h=ind[s]
            if C[h]:
                a=() if N[h]==1 else (-h,)
                for b,k in parts[ind[S^s]].items():
                    d[tuple(sorted(a+b))]+=k
        parts[g]=dict(d)
        if n>=2 and C[g]:
            lower[-g]=dict(d)
        zdist={a:k*m**rank(a) for a,k in d.items()}
        for s in range(1,S+1):
            for a,k in parts[ind[S^s]].items():
                p=a+(ind[s],)
                zdist[p]=zdist.get(p,0)+k*m**rank(a)
        if n<R:
            lower[g]=zdist
        else:
            Gtab[g]=unpack(sum(u*(B[R-j]-K[R-j]) for j,u in enumerate(sums((g,),zdist))))

rows={v for G in Gtab.values() for v in zip(*G) if any(v)}
constants=[tuple(p[0] for p in G) for G in Gtab.values()]
print("pure graphs, distinct nonzero t-coefficient rows:",len(Gtab),len(rows))
print("minima of constant rows:",tuple(map(min,zip(*constants))))
print("minima over all nonzero rows:",tuple(map(min,zip(*rows))))
assert constants[0]==(1,114,720,272)
assert constants[-1]==(135135,3200568,7678944,1370880)

def test(row,u):
    a,b=u.numerator,u.denominator
    e,f,g,h=row
    return e*b**3-f*a*b*b+g*a*a*b-h*a**3

grid=sorted({Fraction(a,128) for a in range(1,257)} |
            {Fraction(1,10),Fraction(1),Fraction(1,12),Fraction(1,8)})
neg=[u for u in grid if all(test(v,u)<0 for v in rows)]
pos=[u for u in grid if neg and u>neg[-1] and all(test(v,u)>0 for v in rows)]
print("strict common grid separator ranges:",(neg[0],neg[-1]) if neg else None,
      (pos[0],pos[-1]) if pos else None)
if neg and pos:
    u=Fraction(1,10) if Fraction(1,10) in neg else neg[len(neg)//2]
    w=Fraction(1) if Fraction(1) in pos else pos[len(pos)//2]
    print("separators, minimum signed cleared values:",
          str(u),str(w),min(-test(v,u) for v in rows),min(test(v,w) for v in rows))

# Concrete three-color example, 7 vertices mod 7: distance 1 full,
# distance 2 single, distance 3 missing. Average the exact m=2 cubics.
buckets=defaultdict(list)
for g in by[R]:
    buckets[tuple(sorted(dict(graphs[g].degree()).values()))].append(g)
@cache
def lookup(mask):
    G=nx.Graph()
    G.add_nodes_from(range(R))
    G.add_edges_from(e for j,e in enumerate(es[R]) if mask>>j&1)
    return next(g for g in buckets[tuple(sorted(dict(G.degree()).values()))]
                if nx.is_isomorphic(G,graphs[g]))
weights=Counter()
for phi in range(1<<(R-1)):
    mask=0
    for j,(a,b) in enumerate(es[R]):
        d=min(b-a,R-b+a)
        if d==1 or (d==2 and ((phi>>a)^(phi>>b))&1==0):
            mask|=1<<j
    weights[lookup(mask)]+=1
g=tuple(sum(h*Gtab[i][j][0] for i,h in weights.items()) for j in range(4))
assert all(v%64==0 for v in g)
g=tuple(v//64 for v in g)
a,b,c,d=g
D=b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
print("mixed circulant at m=2: compatible orbits, Gamma, discriminant",len(weights),g,D)
```
