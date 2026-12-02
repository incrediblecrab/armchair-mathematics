```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from time import monotonic
import networkx as nx
import numpy as np
import sympy as sp

start = monotonic()

def bit(i,j):
    if i>j: i,j=j,i
    return 1 << (j*(j-1)//2+i)

@cache
def pairs(n):
    return tuple((i,j,bit(i,j)) for j in range(n) for i in range(j))

def graph(n,E):
    return n,sum(bit(i,j) for i,j in E)

atlas=defaultdict(list)
for A in nx.graph_atlas_g():
    atlas[len(A)].append(graph(len(A),A.edges()))
C={}
for n in range(8):
    C[n]=np.full(1<<len(pairs(n)),-1,dtype=np.int32)
    perms=list(permutations(range(n)))
    pm=np.array([[bit(p[i],p[j]) for p in perms] for i,j,_ in pairs(n)],dtype=np.int32)
    for _,m in atlas[n]:
        if not m: C[n][0]=0; continue
        masks=pm[[k for k in range(len(pm)) if m>>k&1]].sum(axis=0,dtype=np.int32)
        C[n][masks]=m
    assert C[n].min()>=0

def canon(g):
    n,m=g
    return n,int(C[n][m])

@cache
def sub(g,S):
    n,m=g
    if S==(1<<n)-1: return g
    v=[i for i in range(n) if S>>i&1]
    return canon(graph(len(v),((i,j) for i,j,b in pairs(len(v)) if m&bit(v[i],v[j]))))

@cache
def phases(n):
    out=[]
    def visit(i,B,m):
        if i==n:
            out.append((len(B),m)); return
        visit(i+1,B+[(i,)],m)
        for k,b in enumerate(B):
            visit(i+1,B[:k]+[b+(i,)]+B[k+1:],m+sum(bit(j,i) for j in b))
    visit(0,[],0)
    return out

edge=(0,2,1)
@cache
def graphic(g):
    n,m=g
    if n<=1: return ()
    if m.bit_count()<n-1: return None
    if m==(1<<len(pairs(n)))-1: return ((0,n,m),)
    A=nx.Graph()
    A.add_nodes_from(range(n))
    A.add_edges_from((i,j) for i,j,b in pairs(n) if b&m)
    if not nx.is_connected(A): return None
    if m.bit_count()==n-1: return (edge,)*(n-1)
    return tuple(sorted((0,*sub(g,sum(1<<i for i in B))) for B in nx.biconnected_components(A)))

def gain(g):
    return () if not g[0] else (edge,) if g[0]==1 else ((1,*g),)

@cache
def rank(T):
    return sum(k+n-1 for k,n,m in T)

def join(T,U):
    return tuple(sorted(T+U))

BASE=1<<128
STRIDE=8
d,u=1+BASE**STRIDE,1+BASE
fall=[1]
for j in range(1,8): fall.append(fall[-1]*(u-j))

def options(g,w):
    n,m=g
    if not w:
        T=graphic(g)
        return () if T is None else ((T,1),)
    full=(1<<len(pairs(n)))-1
    if m in (0,full):
        return ((graphic((n,full)),(d*(u if m else 1))**(n-1)),)
    counts=Counter((k,int(C[n][m|p])) for k,p in phases(n))
    out=defaultdict(int)
    for (k,c),v in counts.items():
        T=graphic((n,c))
        if T is not None: out[T]+=v*fall[k-1]
    return tuple((T,v*d**(n-1)) for T,v in out.items())

small_opts=cache(options)
def opts(g,w):
    return options(g,w) if g[0]==7 and w else small_opts(g,w)

def partition(g,w):
    n,m=g
    if not n: return (((),1),)
    out=defaultdict(int)
    full=(1<<n)-1
    for S in range(1,full+1,2):
        for T,a in opts(sub(g,S),w):
            for U,b in parts(sub(g,full^S),w):
                out[join(T,U)]+=a*b
    return tuple(out.items())

small_parts=cache(partition)
def parts(g,w):
    return partition(g,w) if g[0]==7 and w else small_parts(g,w)

def factor(f):
    kind,n,m=f
    g=n,m
    if not kind: return parts(g,False)
    full=(1<<n)-1
    out=defaultdict(int)
    for Z in range(full+1):
        T=gain(sub(g,Z))
        for U,b in parts(sub(g,full^Z),True):
            out[join(T,U)]+=b
    return tuple(out.items())

@cache
def row(T):
    if not T: return (((),1),)
    if len(T)==1: return factor(T[0])
    out=defaultdict(int)
    for U,b in row((T[-1],)):
        for V,c in row(T[:-1]): out[join(U,V)]+=b*c
    return tuple(out.items())

@cache
def W(j):
    return tuple((-1)**(j+i)*comb(j-i,i) for i in range(j//2+1))

@cache
def inversion(T,dual):
    r=rank(T)
    if not r: return (1,)
    m=r-int(dual)
    out=[0]*(m//2+1)
    group={}
    R=factor(T[0]) if dual else row(T)
    for U,v in R:
        if U==T:
            assert v==1
            continue
        s=rank(U)
        assert s<r
        p=inversion(U,False)
        if s not in group: group[s]=[0]*len(p)
        for i,b in enumerate(p): group[s][i]+=b*v
    for s,p in group.items():
        for i,b in enumerate(p):
            for j,c in enumerate(W(m-s)):
                out[i+j]+=(1 if dual else -1)*b*c
    return tuple(out)

def gamma(g):
    result=[]
    for z in inversion(gain(canon(g)),True):
        P={}
        pos=0
        while z:
            b=(z+BASE//2)%BASE-BASE//2
            z=(z-b)//BASE
            i,j=divmod(pos,STRIDE)
            if b:
                assert max(i,j)<g[0]
                P[i,j]=b
            pos+=1
        result.append(P)
    return result

def val(P,dv,uv):
    return sum(c*(dv-1)**i*(uv-1)**j for (i,j),c in P.items())

def times(P,Q):
    out=defaultdict(int)
    for (i,j),a in P.items():
        for (k,l),b in Q.items(): out[i+k,j+l]+=a*b
    return out

# Independent literal-column computation. The group {+1,-1} embeds in F_3.
# The same signed component constraints (including pins and inconsistent cycles)
# determine nullities over C and F_3 for every subset of columns.
def from_columns(n,E):
    cols=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    for i,j,b in pairs(n):
        for h in ((1,-1) if b&E else (1,)):
            cols.append(tuple(int(k==i)-h*int(k==j) for k in range(n)))
    top=(1<<len(cols))-1
    generators=set()
    for y in product(range(3),repeat=n):
        if next((a for a in y if a),0)!=1: continue
        generators.add(sum(1<<j for j,v in enumerate(cols)
                           if sum(a*b for a,b in zip(v,y))%3==0))
    flats={top}
    for F in generators: flats.update([F&G for G in flats])
    flats=sorted(flats,key=lambda s:(s.bit_count(),s))
    N=len(flats)
    up=[[j for j in range(i+1,N) if F&flats[j]==F] for i,F in enumerate(flats)]
    r=[0]*N
    for i,us in enumerate(up):
        for j in us: r[j]=max(r[j],1+r[i])
    assert r[-1]==n and not flats[0]
    H=[None]*N
    H[-1]=[1]
    for s in reversed(range(N-1)):
        mu={s:1}
        ch={v:[0]*(1+r[v]-r[s]) for v in up[s]}
        for k in (s,*up[s]):
            b=mu.get(k,0)
            if not b: continue
            j=r[k]-r[s]
            if k!=s: ch[k][j]+=b
            for v in up[k]:
                mu[v]=mu.get(v,0)-b
                ch[v][j]+=b
        h=[0]*(n-r[s])
        for v,p in ch.items():
            assert sum(p)==0
            c=0
            for j,b in enumerate(p[:-1]):
                c-=(-1)**(r[v]-r[s])*b
                for k,vk in enumerate(H[v]): h[j+k]+=c*vk
        H[s]=h
    counts=Counter(r)
    return tuple(counts[i] for i in range(n+1)),H[0]

X=sp.symbols('x')
for n,E in [(5,[(0,1),(1,2),(2,0),(2,3),(3,4)]),
            (6,[(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,3)])]:
    g=graph(n,E)
    counts,H=from_columns(n,g[1])
    G=tuple(val(p,1,2) for p in gamma(g))
    exp=[sum(b*comb(n-1-2*i,j-i) for i,b in enumerate(G) if 0<=j-i<=n-1-2*i)
         for j in range(n)]
    p=sp.Poly.from_list(H[::-1],X)
    assert H==exp and p.sqf_part().degree()==p.count_roots(-sp.oo,0)==n-1
    print("raw kernel check",n,E,"d,u=1,2","flats",counts,"H",H,"G",G,flush=True)

# Seek the SHARP ratio on the integer quadrant. Each variable is partitioned
# into the points 0,...,h-1 and the ray h+z, z>=0, in shifted coordinates.
for n in (5,6):
    A,B,Q=gamma((n,0))
    def homogeneous(m):
        a,b,c=(val(p,m,1) for p in (A,B,Q))
        return Fraction(b*b,4*a*c)
    bound,m0=min((homogeneous(m),m) for m in range(1,129))
    degree=2*(n-1)
    h=32
    trans=np.array([[k**j for j in range(degree+1)] for k in range(h)]+
                   [[comb(j,i)*h**(j-i) if i<=j else 0 for j in range(degree+1)]
                    for i in range(degree+1)],dtype=object)
    failures=[]
    for ix,g in enumerate(atlas[n]):
        A,B,Q=gamma(g)
        M=np.zeros((degree+1,degree+1),dtype=object)
        for k,c in times(B,B).items(): M[k]+=bound.denominator*c
        for k,c in times(A,Q).items(): M[k]-=4*bound.numerator*c
        table=(trans@M)@trans.T
        if table.min()<0:
            pos=tuple(int(x) for x in np.unravel_index(table.argmin(),table.shape))
            failures.append((ix,pos,int(table[pos])))
    print("sharp bound test",n,len(atlas[n]),"proposed",bound,"attained empty at d",m0,
          "gamma",tuple(val(p,m0,1) for p in gamma((n,0))),
          "failed certificates",len(failures),failures[:3],flush=True)

# Exhaust rank 7 with exact simultaneous signs, not a finite parameter grid.
zs=[Fraction(a,b) for a,b in [(5,64),(1,8),(1,6),(1,5),(1,4),(1,2),
                               (3,4),(1,1),(3,2),(2,1),(5,2),(3,1),(7,2)]]
common=[set(zs),set(zs)]
miss=[]
totalrows=0
for ix,g in enumerate(atlas[7]):
    ps=gamma(g)
    keys=set().union(*(p.keys() for p in ps))
    totalrows+=len(keys)
    rows={k:tuple(p.get(k,0) for p in ps) for k in keys}
    assert all(min(p.values())>=0 and p[0,0]>0 for p in (ps[0],ps[-1]))
    good=[set(),set()]
    for z in zs:
        v=[(-z.numerator)**i*z.denominator**(3-i) for i in range(4)]
        test=[sum(x*y for x,y in zip(R,v)) for R in rows.values()]
        base=sum(x*y for x,y in zip(rows[0,0],v))
        if max(test)<=0 and base<0: good[0].add(z)
        if min(test)>=0 and base>0: good[1].add(z)
    if not any(a<b for a in good[0] for b in good[1]): miss.append(ix)
    for j in range(2): common[j]&=good[j]
    if (ix+1)%250==0: print("rank 7",ix+1,"seconds",round(monotonic()-start,1),flush=True)
print("rank 7 exhaustive",len(atlas[7]),"coefficient rows",totalrows,"uncertified",miss,
      "common -,+ magnitudes",[[str(z) for z in sorted(s)] for s in common],
      "seconds",round(monotonic()-start,1),flush=True)
```
