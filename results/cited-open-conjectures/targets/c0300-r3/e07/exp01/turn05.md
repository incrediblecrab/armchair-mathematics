```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from time import monotonic
import base64, zlib, warnings
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

warnings.filterwarnings("ignore", category=UserWarning, module="networkx")
start = monotonic()

def adj(g):
    return tuple(sum(1 << u for u in g[v]) for v in range(len(g)))

def graph(A):
    g = nx.empty_graph(len(A))
    g.add_edges_from((v,u) for v,row in enumerate(A) for u in range(v) if row >> u & 1)
    return g

def g6(A):
    return nx.to_graph6_bytes(graph(A), header=False).strip().decode()

def unpack(s):
    return [adj(nx.from_graph6_bytes(t)) for t in zlib.decompress(base64.b85decode(s)).splitlines()]

def pack(L):
    return base64.b85encode(zlib.compress("\n".join(map(g6,L)).encode(),9)).decode()

def add(A,i,j):
    A[i] |= 1 << j
    A[j] |= 1 << i

def join(A,B):
    return A + tuple(b << len(A) for b in B)

def deficit(A):
    return sum(3-r.bit_count() for r in A)

def alpha(A):
    @cache
    def f(s):
        if not s:
            return 0
        b = s & -s
        t = s ^ b
        n = A[b.bit_length()-1] & t
        take = 1+f(t & ~n)
        return take if n.bit_count() <= 1 else max(take,f(t))
    return f

class Bank:
    def __init__(self):
        self.b = defaultdict(list)
        self.L = []
        self.seen = set()
    def insert(self,A):
        if A in self.seen:
            return False
        self.seen.add(A)
        g = graph(A)
        key = nx.weisfeiler_lehman_graph_hash(g,iterations=4)
        if any(nx.is_isomorphic(g,h) for h in self.b[key]) or not nx.check_planarity(g)[0]:
            return False
        self.b[key].append(g)
        self.L.append(A)
        return True

B = nx.cycle_graph(8)
B.add_edges_from([(0,4),(3,7)])
B = adj(B)
C16 = unpack("c-mFWI|_g>5QO1AmzvpCi4ejVJb>8QdjG}+AHgZ6_=``+kjn&-79+9B_N22qijWC|BVO=cmtUQ4VZ<vmv#%1}ZAmSJ3Wb12*!%(t3nJ4")
old24 = unpack("c-obaF%H5o3`KV?_3Q*lq^L3xLxnnoD{%h>2O*}GHp%q!pPg^d&t!`<9w1Q>SV$0)p%|1%^Xtk5*VFu(0>wz;esJF3gFC5L^+L!WiC0P9<l`QHJILpl$^|>4enhxeRl571mmhCh@xK`2xBFMmKVhDqZ~k^@-j#jY*nV_yUKz~4*8dIr{+Ck")
target = Bank()
for A in old24:
    assert target.insert(A)

def possible(n,k,D):
    if n==1:
        return (k,D)==(1,3)
    # Deleting one endpoint of a non-tree edge for each such edge
    # leaves a forest, so 4*alpha >= n+D-2.
    return (n>=2 and 3*n<=8*k and 1<=k<n and
            1<=D<=min(n+2,4*k-n+2) and (n-D)%2==0 and (n==2 or D>=8-n))

@cache
def parts(n,k,D,p,lo=(1,0,0)):
    if n==0:
        return ((),) if (k,D)==(0,0) else ()
    if p<=0 or D<=0 or 3*n>8*k:
        return ()
    out = []
    for m in range(lo[0],n+1):
        for h in range((3*m+7)//8,k+1):
            for d in range(1,min(D,m+2)+1):
                key = (m,h,d)
                if key>=lo and possible(*key):
                    for tail in parts(n-m,k-h,D-d,p-1,key):
                        out.append((key,)+tail)
    return tuple(sorted(out,key=lambda t:-len(t)))

def assemblies(P,lo=0):
    if not P:
        yield ()
        return
    for i,A in enumerate(cat(*P[0])):
        if i>=lo:
            for R in assemblies(P[1:],i if P[1:2]==P[:1] else 0):
                yield join(A,R)

class StageLimit(Exception):
    pass

def reconstruct(n,k,D,d,e):
    m = n-1-d
    Dr = D-3-d+2*e
    for h in ([k-1] if d==1 else [k-1,k-2]):
        for P in parts(m,h,Dr,e):
            comps = []
            off = 0
            for z,_,_ in P:
                comps.append(((1<<z)-1)<<off)
                off += z
            for R in assemblies(P):
                if monotonic()-start > 145:
                    raise StageLimit
                deg = [r.bit_count() for r in R]
                ports = [v for v in range(m) if deg[v]<3]
                if sum(max(0,d-t) for t in deg)>e:
                    continue
                need1 = sum(1<<v for v in ports if deg[v]<d)
                need2 = sum(1<<v for v in ports if deg[v]+1<d)
                once = sum(1<<v for v in ports if deg[v]==2)
                if any(deg[v]+d<d for v in ports):
                    continue
                full = (1<<m)-1
                f = alpha(R)
                sites = {t:[(vs,sum(1<<i for i in vs)) for vs in combinations(ports,t)
                            if t!=2 or not (R[vs[0]]>>vs[1]&1)] for t in (1,2)}
                for t in (1,2):
                    if d==1 and e!=t or d==2 and not 1<=e-t<=t:
                        continue
                    for X,x in sites[t]:
                        for Y,y in ([((),0)] if d==1 else sites[e-t]):
                            if d==2 and t==e-t and x>y:
                                continue
                            union = x|y
                            if x&y&once or need1&~union or need2&~(x&y):
                                continue
                            if any(not (c&union) for c in comps):
                                continue
                            if d==2 and (3*(m-union.bit_count())>8*(k-2) or
                                         max(h+1,2+f(full & ~union))!=k):
                                continue
                            H = list(R)+[0]*(d+1)
                            for j,Z in enumerate([X] if d==1 else [X,Y],1):
                                add(H,m,m+j)
                                for i in Z:
                                    add(H,m+j,i)
                            yield tuple(H)
                f.cache_clear()

@cache
def cat(n,k,D):
    if not possible(n,k,D):
        return ()
    if n<=2:
        return ((0,),) if n==1 else (((2,1),) if (k,D)==(1,4) else ())
    if n==8 and k==3:
        return (B,) if D==4 else ()
    if n==16 and k==6:
        return tuple(A for A in C16 if deficit(A)==D)
    bank = Bank()
    for d in (1,2):
        if n<=d+1:
            continue
        for e in range(max(1,d*(d-1)),2*d+1):
            for A in reconstruct(n,k,D,d,e):
                bank.insert(A)
    return tuple(bank.L)

try:
    for e in (3,4):
        before = len(target.L)
        for A in reconstruct(24,9,4,2,e):
            if target.insert(A):
                f = alpha(A)
                assert f((1<<24)-1)==9 and deficit(A)==4
                f.cache_clear()
                if len(target.L)==16:
                    break
        print("24-vertex degree-two-center reconstruction, attachments",e,
              "new types",len(target.L)-before,"seconds",round(monotonic()-start,1),flush=True)
        if len(target.L)==16:
            break
except StageLimit:
    print("order-24 reconstruction time slice ended",flush=True)
print("connected 24 catalog",len(target.L),"of 16; deficits",
      sorted(Counter(map(deficit,target.L)).items()),"packed",pack(target.L),flush=True)

# For an additive split, pass first to the actual induced sides. Thus
# no internal edges need be guessed: the remaining edges are a matching
# between degree-two ports. Each endpoint subset must be cofacial since
# contracting the connected opposite side gives a planar apex extension.
@cache
def portsets(A):
    g = graph(A)
    ports = [v for v in g if g.degree(v)==2]
    autos = [tuple(p[i] for i in range(len(A))) for p in
             nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    out = defaultdict(list)
    for k in range(1,len(ports)+1):
        for X in combinations(ports,k):
            orbit = [tuple(sorted(p[v] for v in X)) for p in autos]
            if X!=min(orbit):
                continue
            h = g.copy()
            h.add_edges_from((len(A),v) for v in X)
            if not nx.check_planarity(h)[0]:
                continue
            stabilizer = {tuple(X.index(p[v]) for v in X) for p,Y in zip(autos,orbit) if Y==X}
            out[k].append((X,stabilizer))
    return out

def maximal(A):
    for i,j in combinations([v for v,r in enumerate(A) if r.bit_count()<3],2):
        if A[i] >> j & 1 or A[i]&A[j]:
            continue
        H = list(A)
        add(H,i,j)
        if nx.check_planarity(graph(H))[0]:
            return False
    return True

def eight(A):
    n = len(A)
    clauses = []
    top = 8*n
    for i in range(n):
        eq = CardEnc.equals(list(range(8*i+1,8*i+9)),3,top_id=top)
        clauses.extend(eq.clauses)
        top = eq.nv
    for i in range(n):
        for j in range(i):
            if A[i]>>j&1:
                clauses.extend([-(8*i+c),-(8*j+c)] for c in range(1,9))
    j = (A[0]&-A[0]).bit_length()-1
    clauses.extend([[1],[2],[3],[8*j+4],[8*j+5],[8*j+6]])
    with Solver(name="g3",bootstrap_with=clauses) as s:
        s.conf_budget(30000)
        if s.solve_limited() is not True:
            return None
        pos = set(s.get_model())
    masks = [sum(1<<i for i in range(n) if 8*i+c in pos) for c in range(1,9)]
    assert all(m.bit_count()==12 and all(not (m>>v&1 and A[v]&m) for v in range(n)) for m in masks)
    assert all(sum(m>>v&1 for m in masks)==3 for v in range(n))
    return masks

hosts = Bank()
sat = []
unresolved = []
summary = Counter()
example = None
complete = True
try:
    for n,L,R in [(8,[B],target.L),(16,C16,C16)]:
        for i,A in enumerate(L):
            for j,H in enumerate(R):
                if n==16 and i>j:
                    continue
                a,b = portsets(A),portsets(H)
                for k in sorted(a.keys()&b.keys(),reverse=True):
                    for X,S in a[k]:
                        for Y,T in b[k]:
                            seen = set()
                            for p in permutations(range(k)):
                                if p in seen:
                                    continue
                                if monotonic()-start>279:
                                    raise StageLimit
                                seen.update(tuple(t[p[s[z]]] for z in range(k)) for s in S for t in T)
                                G = list(join(A,H))
                                for u,v in enumerate(p):
                                    add(G,X[u],n+Y[v])
                                G = tuple(G)
                                if not hosts.insert(G) or not maximal(G):
                                    continue
                                f = alpha(G)
                                assert f((1<<32)-1)==12 and not any(nx.triangles(graph(G)).values())
                                f.cache_clear()
                                sat.append(G)
                                summary[n,48-deficit(G)//2] += 1
                                c = eight(G)
                                if c is None:
                                    unresolved.append(G)
                                elif example is None or k>example[0]:
                                    example = k,g6(G),[f"{m:08x}" for m in c]
except StageLimit:
    complete = False
print("additive-split enumeration finished",complete,"input side catalogs complete",len(target.L)==16,
      "distinct connected tight hosts",len(hosts.L),"edge-maximal",len(sat),
      "by (first split side order,edges)",dict(summary),flush=True)
print("edge-maximal packed",pack(sat),flush=True)
print("exact balance certified",len(sat)-len(unresolved),
      "six-mark witnesses on certified hosts impossible: total intersections 18 > 16",
      "hosts needing unrestricted rational LP",len(unresolved),pack(unresolved),flush=True)
print("example (join size, graph6, eight maximum masks)",example,flush=True)
```
