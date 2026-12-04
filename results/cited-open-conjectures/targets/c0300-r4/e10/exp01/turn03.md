```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

start = monotonic()
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i,x in enumerate(A) for j in bits(x) if i<j)
    return G

def rows(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))

def alpha(A):
    @lru_cache(None)
    def f(m):
        if not m: return 0
        z = m & -m
        return max(f(m^z), 1+f((m^z)&~A[z.bit_length()-1]))
    return f

def key(A):
    N = [tuple(bits(x)) for x in A]
    def visit(c):
        while True:
            sig = [(c[i],tuple(sorted(c[j] for j in n))) for i,n in enumerate(N)]
            idx = {s:k for k,s in enumerate(sorted(set(sig)))}
            nc = tuple(idx[s] for s in sig)
            stable = len(idx)==len(set(c))
            c = nc
            if stable: break
        cells = [[] for _ in idx]
        for i,k in enumerate(c): cells[k].append(i)
        if len(cells)==len(A):
            return tuple(sum(1<<c[j] for j in N[C[0]]) for C in cells)
        C = min((C for C in cells if len(C)>1),key=len)
        return min(visit(c[:i]+(len(cells),)+c[i+1:]) for i in C)
    return visit(tuple(x.bit_count() for x in A))

lo = lambda n:(3*n+7)//8
small = {}
for G in nx.graph_atlas_g():
    if not len(G) or not nx.is_connected(G) or max(dict(G.degree()).values())>3:
        continue
    if any(nx.triangles(G).values()) or not nx.check_planarity(G)[0]: continue
    A = rows(G)
    small.setdefault((len(A),alpha(A)((1<<len(A))-1)),[]).append(A)

def join(parts):
    R,cm = [],[]
    for H in parts:
        off = len(R)
        cm.append(((1<<len(H))-1)<<off)
        R.extend(x<<off for x in H)
    return tuple(R),cm

@lru_cache(None)
def parts(n,a,k,smin=1):
    if not n: return ((),) if not a else ()
    if not k or a<lo(n): return ()
    out = []
    for s in range(smin,n+1):
        if 0<n-s<s: continue
        for b in range(lo(s),min(s,a-lo(n-s))+1):
            tails = parts(n-s,a-b,k-1,s)
            if tails:
                for H in conn(s,b):
                    out.extend((H,)+t for t in tails
                               if not t or len(t[0])!=s or H<=t[0])
    return tuple(out)

@lru_cache(None)
def conn(n,a,cubic=False):
    if n<=7:
        return tuple(H for H in small.get((n,a),())
                     if cubic or min(x.bit_count() for x in H)<3)
    out,seen = [],set()
    for d in range(1,4 if cubic else 3):
        r=n-d-1
        for b in range(max(lo(r),a-d),min(a-1,r)+1):
            for P in parts(r,b,2*d):
                R,cm=join(P)
                deg=[x.bit_count() for x in R]
                if sum(max(0,d-t) for t in deg)>2*d: continue
                need=[sum(1<<i for i,t in enumerate(deg) if d-t>=j) for j in (1,2,3)]
                cap=[sum(1<<i for i,t in enumerate(deg) if 3-t>=j) for j in (1,2,3)]
                L=[sum(1<<i for i in U) for k in range(d-1,3)
                   for U in combinations(bits(cap[0]),k)
                   if k<2 or not R[U[0]]&(1<<U[1])]
                full=(1<<r)-1
                f=alpha(R)
                for links in combinations_with_replacement(L,d):
                    one=two=three=0
                    for x in links:
                        three|=two&x
                        two|=one&x
                        one|=x
                    if any(z&~c or h&~z for z,c,h in zip((one,two,three),cap,need)): continue
                    if any(not m&one for m in cm): continue
                    best=1+b
                    for k in range(2,d+1):
                        if k+b<=best: continue
                        for D in combinations(links,k):
                            m=full
                            for x in D: m&=~x
                            best=max(best,k+f(m))
                    if best!=a: continue
                    A=list(R)+[0]*(d+1)
                    for j,x in enumerate(links,r):
                        A[j]=x|(1<<(n-1))
                        A[-1]|=1<<j
                        for i in bits(x): A[i]|=1<<j
                    A=tuple(A)
                    h=key(A)
                    if h not in seen:
                        seen.add(h)
                        if nx.check_planarity(graph(A))[0]: out.append(A)
                f.cache_clear()
    return tuple(out)

@lru_cache(None)
def blockers(A):
    G=graph(A)
    n=len(A)
    f=alpha(A)
    full=(1<<n)-1
    a=f(full)
    P=[i for i in G if G.degree(i)==2]
    B=[]
    for k in range(1,min(6,len(P))+1):
        for U in combinations(P,k):
            m=sum(1<<i for i in U)
            if any(z&m==z for z in B) or f(full^m)==a: continue
            G.add_edges_from((n,i) for i in U)
            ok=nx.check_planarity(G)[0]
            G.remove_node(n)
            if ok: B.append(m)
    return B

# A shared leaf of the first two centers leaves four private leaves
# (two per center). Both private leaves of a center occur together with
# the other two centers in a 12-set: otherwise their <=4 core ports
# would be a second cofacial blocker disjoint from the clean claw's.
# Hence outside T only the shared leaf, three clean leaves, and core
# vertices can belong to S. At least two of the last two groups are needed.
def screen(A,B):
    n=len(A)
    assert n==21 and B and not any(not x&y for x,y in combinations(B,2))
    ports=sum(1<<i for i,x in enumerate(A) if x.bit_count()==2)
    assert all(x.bit_count()>=2 for x in A)
    L=list(bits(ports))
    pool=IDPool()
    # Rows 0,1: unions of ports of the two respective private-leaf pairs.
    # Rows 2,3,4: ports of the three individual clean leaves.
    e={(r,i):pool.id(('e',r,i)) for r in range(5) for i in L}
    s=[pool.id(('s',i)) for i in range(n+3)]
    cnf=[]
    for i in L:
        cnf.extend([-e[r,i],-e[t,i]] for r,t in combinations(range(5),2))
    for r in range(5):
        k=4 if r<2 else 2
        if len(L)>k:
            cnf.extend(CardEnc.atmost([e[r,i] for i in L],k,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
        if r>=2:
            cnf.extend([-e[r,i],-e[r,j]] for i,j in combinations(L,2) if A[i]&(1<<j))
    sel=[pool.id(('B',m)) for m in B]
    cnf.append(sel)
    for m,h in zip(B,sel):
        for i in bits(m):
            cnf.append([-h]+[e[r,i] for r in (2,3,4)])

    # For each cardinality and selected core vertex, keep the minimal
    # port intersections of independent sets of that cardinality.
    fam={k:[set() for _ in range(n+1)] for k in (7,8)}
    def walk(m,I,k):
        if k>=7:
            p=I&ports
            fam[k][n].add(p)
            for i in bits(I): fam[k][i].add(p)
        if k==8: return
        while m.bit_count()+k>=7 and m:
            z=m&-m
            m^=z
            walk(m&~A[z.bit_length()-1],I|z,k+1)
    walk((1<<n)-1,0,0)
    def minimal(ms):
        ans=[]
        for m in sorted(ms,key=int.bit_count):
            if not any(z&m==z for z in ans): ans.append(m)
        return ans
    fam={k:[minimal(ms) for ms in arr] for k,arr in fam.items()}
    for k,rr in [(8,(0,)),(8,(1,)),(8,(2,3)),(8,(2,4)),(8,(3,4)),(7,(2,3,4))]:
        for v in range(n+3):
            if v>=n and v-n+2 not in rr: continue
            for m in fam[k][min(v,n)]:
                cnf.append([-s[v]]+[e[r,i] for i in bits(m) for r in rr])

    # Distinct compulsory pair tests share one port allocation. Contract
    # each private half-claw to an apex, their shared leaf giving an edge;
    # contract the clean claw separately. Nonplanarity is monotone.
    def contracted(active):
        H=graph(A)
        H.add_nodes_from(range(n,n+3))
        H.add_edge(n,n+1)
        H.add_edges_from((n+min(r,2),i) for r,i in active)
        return nx.check_planarity(H)[0]
    pairs=[]
    with Solver(name='g4',bootstrap_with=cnf) as sat:
        for x,y in combinations(range(n+3),2):
            while sat.solve(assumptions=[s[x],s[y]]):
                pos=set(sat.get_model())
                active=[z for z,q in e.items() if q in pos]
                if contracted(active):
                    pairs.append((x,y))
                    break
                for z in active[:]:
                    test=[w for w in active if w!=z]
                    if not contracted(test): active=test
                # A nonplanar core-to-clean-apex edge can originate at
                # any clean leaf. Use a single clause for this assignment;
                # subsequent models can choose different leaf labels.
                sat.add_clause([-e[z] for z in active])
    return pairs

families={n:conn(n,a,n in (8,16)) for n,a in ((5,2),(8,3),(13,5),(16,6),(21,8))}
print("catalog sizes",{n:len(c) for n,c in families.items()},flush=True)
for sizes in [(21,),(5,8,8),(5,16),(8,13)]:
    hist=Counter()
    for pp in product(*(families[n] for n in sizes)):
        if sizes==(5,8,8) and pp[1]>pp[2]: continue
        B=[]
        off=0
        for H in pp:
            B.extend(m<<off for m in blockers(H))
            off+=len(H)
        if not B:
            hist["no clean blocker"]+=1
            continue
        A,_=join(pp)
        pairs=screen(A,B)
        hist[len(pairs)]+=1
        if pairs:
            print("SURVIVOR",sizes,nx.to_graph6_bytes(graph(A),header=False).strip().decode(),
                  "eligible pairs",len(pairs),"first",pairs[:5],flush=True)
    print("order 21 shared-leaf branch",sizes,dict(hist),
          "elapsed",round(monotonic()-start,1),flush=True)
```
