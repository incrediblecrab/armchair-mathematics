```python
from itertools import combinations
from functools import lru_cache, reduce
from collections import Counter, defaultdict
from math import comb
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which
import networkx as nx
import sympy as sp
from sympy.polys.rings import ring

print("exact solver availability", {s: bool(find_spec(s)) for s in ("z3","sage","pysat","cypari2")}, "libz3",find_library("z3"), {s:which(s) for s in ("z3","qepcad","Singular","Reduce")},flush=True)
def parts(n,k):
    if n==0: yield ()
    for i in range(min(n,k),0,-1):
        for p in parts(n-i,i): yield (i,)+p
def mask(t): return sum(1<<i for i in t)
def bits(m): return [i for i in range(9) if m>>i&1]
def distinct(G,T,bags):
    H=nx.Graph()
    H.add_nodes_from((i,{'c':'r'}) for i in range(8))
    for j,m in enumerate(G+T,8):
        H.add_node(j,c='g' if j<8+len(G) else 't')
        H.add_edges_from((j,i) for i in bits(m))
    key=nx.weisfeiler_lehman_graph_hash(H,node_attr='c',iterations=4)
    if any(nx.is_isomorphic(H,K,node_match=lambda a,b:a==b) for K in bags[key]): return False
    bags[key].append(H)
    return True
def types():
    for s in parts(8,8):
        v=sum(comb(i,2) for i in s)
        if v>16 or v%2: continue
        G=tuple(((1<<n)-1)<<sum(s[:j]) for j,n in enumerate(s))
        C=[mask(t) for t in combinations(range(8),3) if all((g&mask(t)).bit_count()<2 for g in G)]
        lev=[()]
        for _ in range((16-v)//2):
            bags=defaultdict(list); new=[]
            for T in lev:
                for m in C:
                    if all((m&t).bit_count()<2 for t in T):
                        U=tuple(sorted(T+(m,)))
                        if distinct(G,U,bags): new.append(U)
            lev=new
        for T in lev: yield G,T
def plan(L):
    @lru_cache(None)
    def extend(s):
        if s==511: return 0,()
        return min((a+max(0,2-sum((l&s).bit_count()>=2 and bool(l>>i&1) for l in L)),(i,)+o)
                   for i in bits(511^s) for a,o in [extend(s|1<<i)])
    return min((a,f+o) for f in combinations(range(9),4) if all((l&mask(f)).bit_count()<3 for l in L)
               for a,o in [extend(mask(f))])
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def prim(P):
    n=[x for x in P if x]
    if not n: raise ValueError("zero vector")
    g=reduce(lambda a,b:a.gcd(b),n)
    return tuple(x.exquo(g) for x in P)
def chart(L,d,O):
    A,*var=ring(','.join('tuvw'[:d]),sp.ZZ)
    z,o=A.zero,A.one
    P=dict(zip(O,[(o,z,z),(z,o,z),(z,z,o),(o,o,o)]))
    j=0
    for i in O[4:]:
        F=[]
        for l in L:
            U=[a for a in P if l>>a&1]
            if l>>i&1 and len(U)>=2:
                a,b=U[:2]; F.append((prim(cross(P[a],P[b])),P[a],P[b]))
        if len(F)>=2: v=prim(cross(F[0][0],F[1][0]))
        elif F: v=tuple(a+var[j]*b for a,b in zip(*F[0][1:])); j+=1
        else: v=(var[j],var[j+1],o); j+=2
        P[i]=v
    assert j==d
    E=set(); N=set()
    for t in combinations(range(9),3):
        a,b,c=(P[i] for i in t); v=dot(cross(a,b),c)
        zero=any(l&mask(t)==mask(t) for l in L)
        if not v:
            if not zero: raise ValueError("unintended triple")
        elif v.is_ground:
            if zero: raise ValueError("impossible triple")
        elif zero: E.add(v.primitive()[1])
        else: N.update(h for h,k in v.factor_list()[1])
    S=[]
    for f in E:
        for h in N:
            while not f.rem(h): f=f.exquo(h)
        if f.is_ground: raise ValueError("excluded factor")
        S.append(f)
    if d==1 and S:
        f=reduce(lambda a,b:a.gcd(b),S)
        if not sp.polys.polytools.intervals(f.as_expr()): raise ValueError("no real root")
        S=[f]
    return S
hist=Counter()
for i,(G,T) in enumerate(types()):
    L=tuple(sorted(tuple(256|g for g in G)+T))
    d,O=plan(L)
    try: E=chart(L,d,O); status=';'.join(str(f) for f in E) or 'free'
    except ValueError as ex: status=str(ex)
    hist[(d,status)]+=1
    print(i,''.join(str(g.bit_count()) for g in G),','.join(''.join(map(str,bits(t))) for t in T) or '-', ''.join(map(str,O)),d,status)
print("summary",sorted(hist.items()))
```
