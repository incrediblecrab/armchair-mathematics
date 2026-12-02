```python
engine_source = r'''
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb
from fractions import Fraction
import networkx as nx

def bit(i,j):
    if i>j: i,j=j,i
    return 1 << (j*(j-1)//2+i)

def edges(g):
    n,m=g
    return [(i,j) for i,j in combinations(range(n),2) if m & bit(i,j)]

def graph(n,ee):
    return (n,sum(bit(i,j) for i,j in ee))

atlas=defaultdict(list)
canonical={}
for G in nx.graph_atlas_g():
    n=len(G)
    if n>6: continue
    ee=list(G.edges())
    g=graph(n,ee)
    atlas[n].append(g)
    for p in permutations(range(n)):
        canonical[n,sum(bit(p[i],p[j]) for i,j in ee)]=g

def canon(g):
    return canonical.get(g,g)

@cache
def sub(g,S):
    vv=[i for i in range(g[0]) if S>>i&1]
    return canon(graph(len(vv),((a,b) for a,b in combinations(range(len(vv)),2)
                                if g[1]&bit(vv[a],vv[b]))))

@cache
def phase_partitions(n):
    out=[]
    def visit(i,blocks,cliques):
        if i==n:
            out.append((len(blocks),cliques))
            return
        visit(i+1,blocks+[(i,)],cliques)
        for j,B in enumerate(blocks):
            visit(i+1,blocks[:j]+[B+(i,)]+blocks[j+1:],
                  cliques+sum(bit(k,i) for k in B))
    visit(0,[],0)
    return out

@cache
def graphic(g):
    n,m=g
    if n<=1: return ()
    if m.bit_count()<n-1: return None
    if m==(1<<(n*(n-1)//2))-1:
        return ((0,n,m),)
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges(g))
    if not nx.is_connected(G): return None
    return tuple(sorted((0,*sub(g,sum(1<<i for i in B)))
                        for B in nx.biconnected_components(G)))

def gain(g):
    if not g[0]: return ()
    if g[0]==1: return ((0,2,1),)
    return ((1,*g),)

@cache
def rank(T):
    return sum(n-1+kind for kind,n,m in T)

def join(T,U):
    return tuple(sorted(T+U))

@cache
def w(j):
    return tuple((-1)**(j+i)*comb(j-i,i) for i in range(j//2+1))

# Compute simultaneously in a=d-1 and v=u-1 by signed Kronecker packing.
# In a projected strict chain, blocks that leave the zero block going
# downwards are disjoint, and only these blocks get new phase choices.
# Thus deg_a,deg_v <= r-1. For r<=8 an L1 bound per gamma coefficient
# is r!(r+1)! Bell(r) r! 4^r < 2^80: projected flags, coset partitions,
# falling factorials, shifted d powers and the W factors, respectively.
BASE=1<<112
STRIDE=9
d=1+BASE**STRIDE
u=1+BASE

@cache
def opts(g,weighted):
    n,m=g
    if not weighted:
        T=graphic(g)
        return () if T is None else ((T,1),)
    fall=[1]
    for j in range(1,n): fall.append(fall[-1]*(u-j))
    out=defaultdict(int)
    for k,c in phase_partitions(n):
        T=graphic(canon((n,m|c)))
        if T is not None: out[T]+=fall[k-1]
    return tuple((T,val*d**(n-1)) for T,val in out.items())

@cache
def parts(g,weighted):
    n,m=g
    if not n: return (((),1),)
    out=defaultdict(int)
    allv=(1<<n)-1
    for B in range(1,allv+1,2):
        for T,a in opts(sub(g,B),weighted):
            for U,b in parts(sub(g,allv^B),weighted):
                out[join(T,U)]+=a*b
    return tuple(out.items())

@cache
def factor_row(f):
    kind,n,m=f
    g=n,m
    if not kind: return parts(g,False)
    allv=(1<<n)-1
    out=defaultdict(int)
    for Z in range(allv+1):
        T=gain(sub(g,Z))
        for U,b in parts(sub(g,allv^Z),True):
            out[join(T,U)]+=b
    return tuple(out.items())

@cache
def row(T):
    if not T: return (((),1),)
    if len(T)==1: return factor_row(T[0])
    out=defaultdict(int)
    for U,b in factor_row(T[-1]):
        for V,c in row(T[:-1]):
            out[join(U,V)]+=b*c
    return tuple(out.items())

@cache
def compute(T,dual):
    r=rank(T)
    if not r: return (1,)
    target=r-int(dual)
    out=[0]*(target//2+1)
    group={}
    for U,mult in row(T):
        if U==T:
            assert mult==1
            continue
        s=rank(U)
        assert s<r
        p=compute(U,False)
        if s not in group: group[s]=[0]*len(p)
        for i,b in enumerate(p): group[s][i]+=b*mult
    for s,p in group.items():
        for i,b in enumerate(p):
            for j,c in enumerate(w(target-s)):
                out[i+j]+=(1 if dual else -1)*b*c
    return tuple(out)

def gamma(g):
    ans=[]
    for z in compute(gain(canon(g)),True):
        P={}
        pos=0
        while z:
            c=(z+BASE//2)%BASE-BASE//2
            z=(z-c)//BASE
            i,j=divmod(pos,STRIDE)
            if c:
                assert max(i,j)<g[0]
                P[i,j]=c
            pos+=1
        ans.append(P)
    return ans

def val(P,dv,uv):
    return sum(c*(dv-1)**i*(uv-1)**j for (i,j),c in P.items())

def times(P,Q):
    out=defaultdict(int)
    for (i,j),a in P.items():
        for (k,l),b in Q.items(): out[i+k,j+l]+=a*b
    return out

def u_lead(P,dv):
    c=defaultdict(int)
    for (i,j),b in P.items(): c[j]+=b*(dv-1)**i
    j=max(k for k in c if c[k])
    return j,c[j]
'''
import tempfile, os
with tempfile.NamedTemporaryFile(mode="w",prefix="dual_chow_gain_",suffix=".py",delete=False) as f:
    f.write(engine_source)
    engine_path=f.name
print("engine",engine_path,flush=True)
exec(engine_source)

grid=(1,2,3,4,8,32,1024)
for n in (5,6):
    records=[]
    coeff_bounds=[]
    bad_delta=[]
    bad_lead=[]
    min_disc=None
    for ix,g in enumerate(atlas[n]):
        A,B,C=gamma(g)
        baseline=tuple(val(p,1,1) for p in (A,B,C))
        assert baseline=={5:(120,960,360),6:(720,11498,14424)}[n],baseline
        N=times(B,B)
        Q={k:4*c for k,c in times(A,C).items()}
        keys=N.keys()|Q.keys()
        neg=[(k,N.get(k,0)-Q.get(k,0)) for k in keys if N.get(k,0)<Q.get(k,0)]
        if neg: bad_delta.append((ix,len(neg)))
        if all(Q.get(k,0)>=0 and N.get(k,0)>=0 for k in keys):
            coeff_bounds.append((min(Fraction(N.get(k,0),Q[k]) for k in keys if Q.get(k,0)>0),ix))
        candidates=[]
        for dv in grid:
            for uv in grid:
                a,b,c=(val(p,dv,uv) for p in (A,B,C))
                assert min(a,b,c)>0
                disc=b*b-4*a*c
                if min_disc is None or disc<min_disc: min_disc=disc
                candidates.append((Fraction(b*b,4*a*c),dv,str(uv)))
            (i,a),(j,b),(k,c)=(u_lead(p,dv) for p in (A,B,C))
            if 2*j==i+k: candidates.append((Fraction(b*b,4*a*c),dv,"infty"))
            if 2*j<i+k or (2*j==i+k and b*b<=4*a*c): bad_lead.append((ix,dv))
        ratio,dv,uv=min(candidates)
        records.append((ratio,ix,dv,uv))
    print("rank",n,"graphs",len(records),"grid min discriminant",min_disc,
          "negative shifted discriminant coefficients",bad_delta,
          "bad leading terms",bad_lead,flush=True)
    print("coefficientwise ratio bounds available",len(coeff_bounds),
          "weakest",min(coeff_bounds,default=None),flush=True)
    for ratio,ix,dv,uv in sorted(records)[:5]:
        g=atlas[n][ix]
        print("closest",ix,edges(g),"ratio",ratio,"at",dv,uv,
              "G(2,3)",[val(p,2,3) for p in gamma(g)],flush=True)
```
