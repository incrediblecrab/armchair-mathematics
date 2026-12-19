```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def canonical(R):
    sig = [(len(p), tuple(sorted(len(R[w]) for w in p))) for p in R]
    freq = Counter(sig)
    first = min(freq, key=lambda x:(freq[x],x))
    best = None
    for v,row in enumerate(R):
        if sig[v] != first:
            continue
        second = min(sig[u] for u in row)
        for u in row:
            if sig[u] != second:
                continue
            for sign in (-1,1):
                order, anchor, ids = [v], [u], [-1]*len(R)
                ids[v] = 0
                word = bytearray()
                for j,x in enumerate(order):
                    p = R[x]
                    start = p.index(anchor[j])
                    word.append(len(p))
                    for h in range(len(p)):
                        y = p[(start+sign*h)%len(p)]
                        if ids[y]<0:
                            ids[y] = len(order)
                            order.append(y)
                            anchor.append(x)
                        word.append(ids[y])
                if best is None or word<best:
                    best = word
    return bytes(best)

def split(R):
    w = len(R)
    for v,row in enumerate(R):
        D = len(row)
        for j in range(D):
            q = row[j:]+row[:j]
            a = q[0]
            for r in range(1,(D-2)//2+1):
                b = q[r+1]
                V = list(R)
                V[v] = (a,w)+q[r+1:]
                V.append(q[:r+2]+(v,))
                for end,after in ((a,0),(b,1)):
                    k = R[end].index(v)+after
                    V[end] = R[end][:k]+(w,)+R[end][k:]
                for u in q[1:r+1]:
                    V[u] = tuple(w if x==v else x for x in R[u])
                yield tuple(V)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

class Universe:
    def __init__(self,n,a):
        self.n,self.a = n,a
        U = list(combinations(range(n),a+1))
        self.all = (1<<len(U))-1
        self.member = [sum(1<<j for j,s in enumerate(U) if v in s) for v in range(n)]
        self.pair = {e:self.member[e[0]] & self.member[e[1]] for e in combinations(range(n),2)}
        self.rows = np.array([[u*n+v for u,v in combinations(s,2)] for s in U],np.int16)
    @lru_cache(maxsize=60000)
    def bad(self,v,nbr):
        one = two = three = 0
        for u in bits(nbr):
            out = self.all ^ self.member[u]
            three |= two & out
            two |= one & out
            one |= out
        return self.member[v] & ~three, self.member[v] & ~two

def search(R,U,lo,hi,ocap,stats):
    n = len(R)
    E = sorted((u,v) for u,row in enumerate(R) for v in row if u<v)
    m = len(E)
    full = (1<<m)-1
    row = [U.pair[e] for e in E]
    stars = [sum(1<<i for i,e in enumerate(E) if v in e) for v in range(n)]
    F,Q = 0,full
    while True:
        for star in stars:
            p = star & Q
            if p.bit_count()<3:
                return
            if p.bit_count()==3:
                F |= p
        if F & ~Q or F.bit_count()>hi or Q.bit_count()<lo:
            return
        cover = multi = fc = fm = 0
        nbr = [0]*n
        for i in bits(Q):
            u,v = E[i]
            nbr[u] |= 1<<v
            nbr[v] |= 1<<u
            b = row[i]
            multi |= cover & b
            cover |= b
            if F & (1<<i):
                fm |= fc & b
                fc |= b
        if cover!=U.all:
            return
        bad,verybad = zip(*(U.bad(v,p) for v,p in enumerate(nbr)))
        forced,allowed = F,Q
        priv = [0]*m
        for i in bits(Q):
            u,v = E[i]
            blocked = verybad[u] | verybad[v] | (fm if F & (1<<i) else fc)
            for x in range(n):
                if x!=u and x!=v:
                    blocked |= bad[x]
            priv[i] = row[i] & ~blocked
            if not priv[i]:
                allowed ^= 1<<i
            if row[i] & ~multi:
                forced |= 1<<i
        if forced & ~allowed or forced.bit_count()>hi or allowed.bit_count()<lo:
            return
        if (F,Q)==(forced,allowed):
            break
        F,Q = forced,allowed

    ei = {e:i for i,e in enumerate(E)}
    faces = [[ei[e] for e in ((u,v),(v,w),(u,w))]
             for u,v,w in combinations(range(n),3)
             if all(e in ei for e in ((u,v),(v,w),(u,w)))]
    assert len(faces)==2*n-4
    if sum(all(F & (1<<i) for i in f) for f in faces)>ocap:
        return
    stats["hosts sent to SAT"] += 1
    lookup = np.zeros(n*n,np.int64)
    for i in bits(Q):
        u,v = E[i]
        lookup[n*u+v] = 1<<i
    M = np.bitwise_or.reduce(lookup[U.rows],axis=1).tolist()
    clauses = [[i+1] for i in bits(F)] + [[-i-1] for i in bits(full^Q)]
    free = Q ^ F
    inv = [[] for _ in E]
    for s in sorted({s for s in M if not s & F},key=int.bit_count):
        ids = list(bits(s))
        assert ids
        if not any((old & s)==old for i in ids for old in inv[i]):
            inv[ids[0]].append(s)
            clauses.append([i+1 for i in ids])
    top,aux = m,{}
    for i in bits(Q):
        opts = {M[j] & free & ~(1<<i) for j in bits(priv[i])}
        if 0 in opts:
            continue
        c,mins = [-i-1],[]
        for s in sorted(opts,key=int.bit_count):
            if any((z & s)==z for z in mins):
                continue
            mins.append(s)
            if s.bit_count()==1:
                c.append(-s.bit_length())
            else:
                if s not in aux:
                    top += 1
                    aux[s] = top
                    clauses.extend([[-top,-j-1] for j in bits(s)])
                c.append(aux[s])
        clauses.append(c)
    for star in stars:
        p = list(bits(star & Q))
        clauses.extend([i+1 for i in c] for c in combinations(p,len(p)-2))

    # Odd-face test INSIDE the search. Deleted primal edges merge host
    # triangles. A dual edge along such a deletion toggles its two faces.
    # In each merged component all flags can be paired away except its
    # parity. Thus the minimum possible number of flags is exactly the
    # number of odd faces in the inherited embedding.
    toggle = {}
    for i in bits(full ^ F):
        top += 1
        toggle[i] = top
        if Q & (1<<i):
            clauses.append([-top,-i-1])
    flags = []
    for f in faces:
        top += 1
        flags.append(top)
        t = [toggle[i] for i in f if i in toggle]
        for s in range(1<<len(t)):
            if s.bit_count()%2==0:
                clauses.append([top]+[-v if s & (1<<j) else v for j,v in enumerate(t)])
    fv = [i+1 for i in bits(free)]
    for fn,lits,k in ((CardEnc.atleast,fv,lo-F.bit_count()),
                      (CardEnc.atmost,fv,hi-F.bit_count()),(CardEnc.atmost,flags,ocap)):
        if (fn==CardEnc.atleast and k<=0) or (fn==CardEnc.atmost and k>=len(lits)):
            continue
        enc = fn(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        clauses.extend(enc.clauses)
    with Solver(name='g4',bootstrap_with=clauses) as solver:
        while solver.solve():
            kept = [v-1 for v in solver.get_model() if 1<=v<=m]
            solver.add_clause([-i-1 for i in kept])
            mask = sum(1<<i for i in kept)
            hits = {s & mask for s in M}
            assert 0 not in hits and all((1<<i) in hits for i in kept)
            H = nx.Graph()
            H.add_nodes_from(range(n))
            H.add_edges_from(E[i] for i in kept)
            if not nx.is_biconnected(H):
                continue
            dual = nx.Graph()
            dual.add_nodes_from(range(len(faces)))
            for i in bits(full ^ mask):
                p,q = (j for j,f in enumerate(faces) if i in f)
                dual.add_edge(p,q)
            lengths = sorted(3*len(c)-2*dual.subgraph(c).number_of_edges()
                             for c in nx.connected_components(dual))
            assert len(lengths)==len(kept)-n+2 and sum(lengths)==2*len(kept)
            assert sum(L%2 for L in lengths)<=ocap
            yield H,lengths

start = monotonic()
def rotation(G):
    ok,emb = nx.check_planarity(G)
    assert ok
    return tuple(tuple(emb.neighbors_cw_order(v)) for v in range(len(G)))

K4 = rotation(nx.complete_graph(4))
assert len(list(search(K4,Universe(4,1),6,6,4,Counter())))==1
assert not list(search(K4,Universe(4,1),6,6,2,Counter()))
layer = [rotation(nx.octahedral_graph())]
for n in range(7,16):
    distinct = {}
    for R in layer:
        for V in split(R):
            distinct.setdefault(canonical(V),V)
    layer = [v for k,v in sorted(distinct.items())]
    print("order",n,"4-connected hosts by splitting",len(layer),flush=True)
    if n==14:
        assert len(layer)==1357

# Keep the time budget separate from completeness: provide a deterministic
# continuation index for each independence number if a pass is unfinished.
found = []
for a,lo,hi in [(4,31,32),(5,27,30),(6,23,28)]:
    U = Universe(15,a)
    d = 15-2*a
    count,stats = Counter(),Counter()
    done = 0
    for R in layer:
        for H,L in search(R,U,lo,hi,2*d-2,stats):
            count[H.number_of_edges(),sum(x%2 for x in L)] += 1
            if not any(nx.is_isomorphic(H,J) for J in found):
                found.append(H)
                E = sorted(tuple(sorted(e)) for e in H.edges())
                tau = min(sum(not (((s>>u) ^ (s>>v)) & 1) for u,v in E)
                          for s in range(1<<14))
                print("new root","a,d,tau",a,d,tau,"face lengths",L,"edges",E,flush=True)
        done += 1
        if monotonic()-start>267:
            break
    print("alpha",a,"completed sorted hosts [0,%d) of %d"%(done,len(layer)),
          "models by (m,odd faces)",sorted(count.items()),dict(stats),
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>267:
        break
```
