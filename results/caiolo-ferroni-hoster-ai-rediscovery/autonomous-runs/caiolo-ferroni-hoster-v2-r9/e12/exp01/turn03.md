```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, gcd
from time import monotonic
import networkx as nx

# Self-contained: no files from earlier runs are needed.
start = monotonic()
def bit(i,j):
    if i>j: i,j=j,i
    return 1 << (j*(j-1)//2+i)

def graph(n,E):
    return n,sum(bit(i,j) for i,j in E)

@cache
def pairs(n):
    return tuple((i,j,bit(i,j)) for i,j in combinations(range(n),2))

def edges(g):
    return [(i,j) for i,j,b in pairs(g[0]) if g[1]&b]

small={}
for A in nx.graph_atlas_g():
    n=len(A)
    if n>6: continue
    E=list(A.edges())
    g=graph(n,E)
    for p in permutations(range(n)):
        small[n,sum(bit(p[i],p[j]) for i,j in E)]=g

@cache
def members(S):
    return tuple(i for i in range(S.bit_length()) if S>>i&1)

@cache
def canon(g):
    n,m=g
    if n<=6: return small[g]
    if not m or m==(1<<len(pairs(n)))-1: return g
    adj=[0]*n
    for i,j in edges(g):
        adj[i]|=1<<j
        adj[j]|=1<<i
    def search(cells):
        while True:
            new=[]
            for C in cells:
                bins={}
                for i in members(C):
                    sig=tuple((adj[i]&S).bit_count() for S in cells)
                    bins[sig]=bins.get(sig,0)|(1<<i)
                new.extend(bins[s] for s in sorted(bins))
            if len(new)==len(cells): break
            cells=new
        for k,C in enumerate(cells):
            reps=[]
            for i in members(C):
                if not any(((adj[i]^adj[j]) & ~((1<<i)|(1<<j)))==0 for j in reps):
                    reps.append(i)
            if len(reps)>1:
                return min(search(cells[:k]+[1<<i,C^(1<<i)]+cells[k+1:]) for i in reps)
        p=[i for C in cells for i in members(C)]
        return sum(b for i,j,b in pairs(n) if adj[p[i]]>>p[j]&1)
    return n,search([(1<<n)-1])

@cache
def sub(g,S):
    v=members(S)
    n=len(v)
    return canon((n,sum(b for i,j,b in pairs(n) if g[1]&bit(v[i],v[j]))))

@cache
def phase(n):
    ans=[]
    def visit(i,blocks,m):
        if i==n:
            ans.append((len(blocks),m))
            return
        visit(i+1,blocks+[(i,)],m)
        for j,B in enumerate(blocks):
            visit(i+1,blocks[:j]+[B+(i,)]+blocks[j+1:],m+sum(bit(k,i) for k in B))
    visit(0,[],0)
    return ans

edge=(0,2,1)

@cache
def graphic(g):
    n,m=g
    if n<=1: return ()
    if m.bit_count()<n-1: return None
    if m==(1<<len(pairs(n)))-1: return ((0,n,m),)
    A=nx.Graph()
    A.add_nodes_from(range(n))
    A.add_edges_from(edges(g))
    if not nx.is_connected(A): return None
    if m.bit_count()==n-1: return (edge,)*(n-1)
    return tuple(sorted((0,*sub(g,sum(1<<i for i in B))) for B in nx.biconnected_components(A)))

def gain(g):
    n,m=g
    return () if not n else (edge,) if n==1 else ((1,n,m),)

def join(T,U):
    return tuple(sorted(T+U))

@cache
def rank(T):
    return sum(k+n-1 for k,n,m in T)

# Signed digit packing of the exact polynomial in d-1,u-1.
# At most r-1 independent phases are assigned along any projected flag.
# The absolute digit bound r!(r+1)! Bell(r) r! 4^r is <2^80 for r<=8.
BASE=1<<144
STRIDE=9
d=1+BASE**STRIDE
u=1+BASE

@cache
def opts(g,weighted):
    n,m=g
    if not weighted:
        T=graphic(g)
        return () if T is None else ((T,1),)
    complete=(1<<len(pairs(n)))-1
    if not m or m==complete:
        T=graphic((n,complete))
        return ((T,(d*(u if m else 1))**(n-1)),)
    fall=[1]
    for j in range(1,n): fall.append(fall[-1]*(u-j))
    out=defaultdict(int)
    for k,c in phase(n):
        T=graphic(canon((n,m|c)))
        if T is not None: out[T]+=fall[k-1]
    return tuple((T,v*d**(n-1)) for T,v in out.items())

@cache
def parts(g,weighted):
    n,m=g
    if not n: return (((),1),)
    out=defaultdict(int)
    full=(1<<n)-1
    for B in range(1,full+1,2):
        for T,a in opts(sub(g,B),weighted):
            for U,b in parts(sub(g,full^B),weighted):
                out[join(T,U)]+=a*b
    return tuple(out.items())

@cache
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
    for U,b in factor(T[-1]):
        for V,c in row(T[:-1]):
            out[join(U,V)]+=b*c
    return tuple(out.items())

@cache
def W(j):
    return tuple((-1)**(j+i)*comb(j-i,i) for i in range(j//2+1))

@cache
def invert(T,dual):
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
        p=invert(U,False)
        if s not in group: group[s]=[0]*len(p)
        for i,b in enumerate(p): group[s][i]+=b*mult
    for s,p in group.items():
        for i,b in enumerate(p):
            for j,c in enumerate(W(target-s)):
                out[i+j]+=(1 if dual else -1)*b*c
    return tuple(out)

def gamma(g):
    ps=[]
    for z in invert(gain(canon(g)),True):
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
        ps.append(P)
    return ps

def value(ps,d0,u0):
    return tuple(sum(c*(d0-1)**i*(u0-1)**j for (i,j),c in P.items()) for P in ps)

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

def disc(a,b,c,e):
    return b*b*c*c-4*a*c**3-4*b**3*e-27*a*a*e*e+18*a*b*c*e

def shapes(n):
    E=[(i,j) for i,j,b in pairs(n)]
    match=[(2*i,2*i+1) for i in range(n//2)]
    cases={'empty':[], 'one':[(0,1)], 'two_disjoint':match[:2], 'wedge':[(0,1),(1,2)],
           'matching':match,'star':[(0,i) for i in range(1,n)],
           'path':[(i,i+1) for i in range(n-1)],
           'cycle':[(i,(i+1)%n) for i in range(n)],
           'bipartite_2':[(i,j) for i in range(2) for j in range(2,n)]}
    for k in range(3,n): cases['clique'+str(k)]=list(combinations(range(k),2))
    ans={}
    for name,e in cases.items():
        g=graph(n,e)
        ans.setdefault(canon(g),name)
        ans.setdefault(canon((n,((1<<len(E))-1)^g[1])),'co_'+name)
    return ans

zs=sorted(set([Fraction(i,64) for i in range(1,129)]+
              [Fraction(i,8) for i in range(17,97)]+[Fraction(16),Fraction(24)]))
powers={z:tuple((-z.numerator)**i*z.denominator**(3-i) for i in range(4)) for z in zs}
grid=(1,2,3,6,9,16,128,4096)
seen={}
for n in (7,8):
    common=[set(zs),set(zs)]
    all_sturm=set()
    failures=[]
    best=[]
    fam=shapes(n)
    for g,name in fam.items():
        ps=gamma(g)
        keys=set().union(*(p.keys() for p in ps))
        rows={k:tuple(p.get(k,0) for p in ps) for k in keys}
        endpoints=all(p.get((0,0),0)>0 and min(p.values())>=0 for p in (ps[0],ps[-1]))
        signs=[set(),set()]
        for z,V in powers.items():
            vals=[sum(a*b for a,b in zip(R,V)) for R in rows.values()]
            const=sum(a*b for a,b in zip(rows[0,0],V))
            if max(vals)<=0 and const<0: signs[0].add(z)
            if min(vals)>=0 and const>0: signs[1].add(z)
        certified=endpoints and signs[0] and signs[1] and min(signs[0])<max(signs[1])
        if not certified: failures.append(name)
        for i in range(2): common[i]&=signs[i]
        lowest=None
        for dv in grid:
            for uv in grid:
                G=value(ps,dv,uv)
                assert min(G)>0
                result=seen.get(G)
                if result is None: seen[G]=result=sturm(G)
                sq,vm,v0=result
                all_sturm.add(result)
                if vm-v0<sq:
                    print("CANDIDATE",n,name,edges(g),dv,uv,G,result,flush=True)
                    raise SystemExit
                if dv>1 and uv>1:
                    a,b,c,e=G
                    q=Fraction(disc(*G),b*b*c*c)
                    if lowest is None or q<lowest[0]: lowest=q,dv,uv,G
        best.append((*lowest,name))
        print("done",n,name,"quadrant",bool(certified),"G(2,3)",value(ps,2,3),
              "sec",round(monotonic()-start,1),flush=True)
    print("SUMMARY",n,len(fam),"Sturm",all_sturm,"quadrant uncertified",failures,
          "common negative-sign magnitudes",[str(min(common[0])),str(max(common[0]))] if common[0] else [],
          "common positive-sign magnitudes",[str(min(common[1])),str(max(common[1]))] if common[1] else [],
          "closest",sorted(best)[:3],flush=True)
```
