```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, permutations
from math import comb, gcd
from fractions import Fraction
from time import monotonic
import networkx as nx
import numpy as np

start = monotonic()

def bit(i,j):
    if i>j: i,j=j,i
    return 1 << (j*(j-1)//2+i)

@cache
def pairs(n):
    return tuple((i,j,bit(i,j)) for j in range(n) for i in range(j))

atlas=defaultdict(list)
for g in nx.graph_atlas_g():
    atlas[len(g)].append(sum(bit(i,j) for i,j in g.edges()))

# For any labeling on <=7 vertices, record both its atlas index and
# an explicit permutation from its representative to that labeling.
CID={}
PINV={}
for n in range(8):
    pp=list(permutations(range(n)))
    z=1<<len(pairs(n))
    ids=np.full(z,-1,dtype=np.int16)
    pi=np.zeros(z,dtype=np.int16)
    permuted=np.array([[bit(p[i],p[j]) for p in pp] for i,j,b in pairs(n)],dtype=np.int32)
    autos=[]
    for ix,m in enumerate(atlas[n]):
        masks=(permuted[[l for l in range(len(permuted)) if m>>l&1]].sum(axis=0,dtype=np.int32)
               if m else np.zeros(len(pp),dtype=np.int32))
        ids[masks]=ix
        pi[masks]=np.arange(len(pp),dtype=np.int16)
        autos.append(np.flatnonzero(masks==m))
    assert ids.min()>=0
    CID[n]=ids
    if n==7:
        perm7=pi
        for k,p in enumerate(pp):
            PINV[k]=[sum(1<<j for j in range(7) if s>>p[j]&1) for s in range(128)]
        back=np.array(list(PINV.values()),dtype=np.uint8)
        del PINV
        orbit=np.array([back[a,:].min(axis=0) for a in autos],dtype=np.uint8)

def rooted(M):
    low=M&((1<<21)-1)
    ix=CID[7][low].astype(np.int32)
    return 128*ix+orbit[ix,back[perm7[low],M>>21]]

def induce(M,v):
    ans=np.zeros_like(M)
    for i,j,b in pairs(len(v)):
        k=bit(v[i],v[j]).bit_length()-1
        ans|=((M>>k)&1)*b
    return ans

# Every 8-vertex graph is obtained by adding a vertex to an atlas graph.
# Its unrooted key is the least rooted key over its eight root choices.
raw=np.repeat(np.array(atlas[7],dtype=np.int32),128)
raw|=np.tile(np.arange(128,dtype=np.int32)<<21,len(atlas[7]))
key=rooted(raw)
for i in range(7):
    key=np.minimum(key,rooted(induce(raw,[j for j in range(8) if i!=j]+[i])))
keys,at=np.unique(key,return_index=True)
graphs=raw[at]
N=len(graphs)
assert N==12346
root_to_id=np.searchsorted(keys,key).astype(np.int16)
def id8(M):
    return root_to_id[rooted(M)]
assert np.array_equal(id8(graphs),np.arange(N))
print("complete rank-eight catalog",N,"seconds",round(monotonic()-start,1),flush=True)

# A graph of size <=7 is represented below by (size, atlas index).
@cache
def sub(g,S):
    n,ix=g
    if S==(1<<n)-1: return g
    m=atlas[n][ix]
    v=[i for i in range(n) if S>>i&1]
    h=sum(b for i,j,b in pairs(len(v)) if m&bit(v[i],v[j]))
    return len(v),int(CID[len(v)][h])

@cache
def phases(n):
    out=[]
    def visit(i,B,m):
        if i==n:
            out.append((len(B),m))
            return
        visit(i+1,B+[(i,)],m)
        for k,b in enumerate(B):
            visit(i+1,B[:k]+[b+(i,)]+B[k+1:],m+sum(bit(j,i) for j in b))
    visit(0,[],0)
    return out

edge=(0,2,int(CID[2][1]))
@cache
def graphic(g):
    n,ix=g
    m=atlas[n][ix]
    if n<=1: return ()
    if m.bit_count()<n-1: return None
    if m==(1<<len(pairs(n)))-1: return ((0,*g),)
    A=nx.Graph()
    A.add_nodes_from(range(n))
    A.add_edges_from((i,j) for i,j,b in pairs(n) if b&m)
    if not nx.is_connected(A): return None
    if m.bit_count()==n-1: return (edge,)*(n-1)
    return tuple(sorted((0,*sub(g,sum(1<<i for i in B))) for B in nx.biconnected_components(A)))

def gain(g):
    return () if not g[0] else (edge,) if g[0]==1 else ((1,*g),)
def join(T,U):
    return tuple(sorted(T+U))
@cache
def rank(T):
    return sum(k+n-1 for k,n,ix in T)

BASE=1<<128
STRIDE=8
d,u=1+BASE**STRIDE,1+BASE
fall=[1]
for j in range(1,8): fall.append(fall[-1]*(u-j))

def options(g,w):
    n,ix=g
    if not w:
        T=graphic(g)
        return () if T is None else ((T,1),)
    m=atlas[n][ix]
    full=(1<<len(pairs(n)))-1
    if m in (0,full):
        return ((graphic((n,int(CID[n][full]))),(d*(u if m else 1))**(n-1)),)
    counts=Counter((k,int(CID[n][m|p])) for k,p in phases(n))
    out=defaultdict(int)
    for (k,c),v in counts.items():
        T=graphic((n,c))
        if T is not None: out[T]+=v*fall[k-1]
    return tuple((T,v*d**(n-1)) for T,v in out.items())
smallopts=cache(options)
bigopts=lru_cache(8)(options)
def opts(g,w):
    return (bigopts if g[0]==7 and w else smallopts)(g,w)

def partition(g,w):
    n,ix=g
    if not n: return (((),1),)
    full=(1<<n)-1
    out=defaultdict(int)
    for S in range(1,full+1,2):
        for T,a in opts(sub(g,S),w):
            for U,b in parts(sub(g,full^S),w):
                out[join(T,U)]+=a*b
    return tuple(out.items())
smallparts=cache(partition)
bigparts=lru_cache(8)(partition)
def parts(g,w):
    return (bigparts if g[0]==7 and w else smallparts)(g,w)

def fact(f):
    kind,n,ix=f
    g=n,ix
    if not kind: return parts(g,False)
    full=(1<<n)-1
    out=defaultdict(int)
    for S in range(full+1):
        T=gain(sub(g,S))
        for U,b in parts(sub(g,full^S),True): out[join(T,U)]+=b
    return tuple(out.items())

@cache
def row(T):
    if not T: return (((),1),)
    if len(T)==1: return fact(T[0])
    out=defaultdict(int)
    for U,b in row((T[-1],)):
        for V,c in row(T[:-1]): out[join(U,V)]+=b*c
    return tuple(out.items())

@cache
def W(j):
    return tuple((-1)**(j+i)*comb(j-i,i) for i in range(j//2+1))

@cache
def J(T):
    if not T: return (1,)
    r=rank(T)
    group={}
    R=fact(T[0]) if len(T)==1 and T[0][:2]==(1,7) else row(T)
    for U,m in R:
        if U==T:
            assert m==1
            continue
        s=rank(U)
        assert s<r
        p=J(U)
        if s not in group: group[s]=[0]*len(p)
        for i,v in enumerate(p): group[s][i]+=v*m
    out=[0]*(r//2+1)
    for s,p in group.items():
        for i,v in enumerate(p):
            for j,b in enumerate(W(r-s)): out[i+j]-=v*b
    return tuple(out)

@cache
def V(T):
    p=[0]*4
    for i,c in enumerate(J(T)):
        for j,b in enumerate(W(7-rank(T))): p[i+j]+=b*c
    return tuple(p)

def grouped(L,R):
    p=[0]*4
    for T,a in L:
        for U,b in R:
            m=a*b
            for j,z in enumerate(V(join(T,U))): p[j]+=m*z
    return tuple(p)

# For each proper cut prepare three vector sums. The complementary part
# has no zero block. On the marked side use, respectively, a connected
# unweighted block, a connected phased block, or the whole zero block.
H=np.zeros((N,4),dtype=object)
JG=np.zeros((N,4),dtype=np.int64)
for s in range(1,8):
    t=8-s
    shape=(len(atlas[s]),len(atlas[t]),4)
    tabG=np.empty(shape,dtype=np.int64)
    tabB=np.empty(shape,dtype=object)
    tabZ=np.empty(shape,dtype=object)
    for i in range(shape[0]):
        g=s,i
        L0=opts(g,False)
        L1=opts(g,True)
        LZ=((gain(g),1),)
        for j in range(shape[1]):
            h=t,j
            tabG[i,j]=grouped(L0,parts(h,False))
            R=parts(h,True)
            tabB[i,j]=grouped(L1,R)
            tabZ[i,j]=grouped(LZ,R)
    for v in combinations(range(8),s):
        v2=tuple(i for i in range(8) if i not in v)
        i=CID[s][induce(graphs,v)]
        j=CID[t][induce(graphs,v2)]
        H+=tabZ[i,j]
        if v[0]==0:
            H+=tabB[i,j]
            JG-=tabG[i,j]
    print("cut size",s,"seconds",round(monotonic()-start,1),flush=True)

# The remaining nonzero block is the full vertex set. Its lower interval
# is graphic on D union the phase cliques; JG already inverted its proper
# connected-partition flats. Disconnected full blocks must be discarded.
for i,m in enumerate(map(int,graphs)):
    A=nx.Graph()
    A.add_nodes_from(range(8))
    A.add_edges_from((i,j) for i,j,b in pairs(8) if b&m)
    if not nx.is_connected(A): JG[i]=0
assert int(np.abs(JG).max())*len(phases(8)) < (1<<62)
for k in range(1,9):
    nums=np.zeros_like(JG)
    for j,c in phases(8):
        if j==k: nums+=JG[id8(graphs|c)]
    H+=nums.astype(object)*(d**7*fall[k-1])
print("all full-block sums finished","seconds",round(monotonic()-start,1),flush=True)

def digits(z):
    p={}
    k=0
    while z:
        a=(z+BASE//2)%BASE-BASE//2
        z=(z-a)//BASE
        if a:
            i,j=divmod(k,STRIDE)
            assert max(i,j)<=7
            p[i,j]=a
        k+=1
    return p

def strictpos(z):
    p=digits(z)
    return p.get((0,0),0)>0 and min(p.values())>=0

def primitive(p):
    while p and not p[-1]: p.pop()
    h=0
    for v in p: h=gcd(h,v)
    return [v//h for v in p] if h>1 else p

def sturm(g):
    P=primitive(list(g))
    seq=[P,primitive([i*P[i] for i in range(1,len(P))])]
    while seq[-1]:
        a=seq[-2][:]
        b=seq[-1]
        while a and len(a)>=len(b):
            shift=len(a)-len(b)
            c=a[-1]*(1 if b[-1]>0 else -1)
            a=[v*abs(b[-1]) for v in a]
            for i,v in enumerate(b): a[shift+i]-=c*v
            a=primitive(a)
        seq.append([-v for v in a])
    seq.pop()
    def variations(s):
        s=[v for v in s if v]
        return sum((a>0)!=(b>0) for a,b in zip(s,s[1:]))
    return (len(P)-len(seq[-1]),
            variations([(-1)**(len(p)-1)*p[-1] for p in seq]),
            variations([p[0] for p in seq]))

zs=[Fraction(a,b) for a,b in [(3,64),(1,16),(5,64),(3,32),(1,8),(3,16),
                               (19,64),(1,3),(1,2),(3,4),(61,64),(1,1)]]
common=[set(zs),set(zs)]
miss=[]
rows=0
st=Counter()
mins=None
for ix,P in enumerate(H):
    ps=[digits(z) for z in P]
    assert all(p[0,0]>0 and min(p.values())>=0 for p in (ps[0],ps[-1]))
    rows+=len(set().union(*(p.keys() for p in ps)))
    good=[set(),set()]
    for z in zs:
        v=sum(b*(-z.numerator)**i*z.denominator**(3-i) for i,b in enumerate(P))
        if strictpos(-v): good[0].add(z)
        if strictpos(v): good[1].add(z)
    if not any(a<b for a in good[0] for b in good[1]): miss.append(ix)
    for j in range(2): common[j]&=good[j]
    G=tuple(sum(v*(2**j) for (i,j),v in p.items()) for p in ps)  # d=2, u=3
    res=sturm(G)
    st[res]+=1
    if res[0]!=res[1]-res[2]:
        print("CANDIDATE",int(graphs[ix]),"edges",[(i,j) for i,j,b in pairs(8) if int(graphs[ix])&b],
              "d,u",2,3,"gamma",G,"Sturm",res,flush=True)
        break
    a,b,c,e=G
    discr=b*b*c*c-4*a*c**3-4*b**3*e-27*a*a*e*e+18*a*b*c*e
    q=Fraction(discr,b*b*c*c)
    if mins is None or q<mins[0]: mins=q,int(graphs[ix]),G
    if int(graphs[ix]) in (0,(1<<28)-1):
        expected={0:(2027025,83714376,381534816,224722944),
                  (1<<28)-1:(2131900225,73384794168,286632069024,145851991040)}
        assert G==expected[int(graphs[ix])]
print("rank 8 graphs",N,"coefficient rows",rows,"quadrant uncertified",len(miss),miss[:15],
      "common -,+ magnitudes",[[str(z) for z in sorted(s)] for s in common],
      "Sturm d=2,u=3",dict(st),"smallest normalized discriminant there",mins,
      "seconds",round(monotonic()-start,1),flush=True)
```
