```python
from itertools import combinations as C
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

# In a K4-free, AP5-free domain the red neighbourhood of any vertex is
# triangle-free, hence has size <=9 (the 10-vertex edge contradiction).
# On 15 vertices with <=39 blue edges some vertex has red degree exactly 9.
# The same is true on 14 vertices with <=34 blue edges: otherwise the
# minimum blue degree is 5, giving >=35 blue edges.
# Split at such a vertex v, A=N_red(v), B=N_blue(v). First RELAX order
# on A+B, retaining the exact unordered types possible on ordered A.

def representatives(graphs):
    buckets=defaultdict(list)
    for G in graphs:
        key=tuple(sorted(d for _,d in G.degree()))
        if not any(nx.is_isomorphic(G,H) for H in buckets[key]):
            buckets[key].append(G.copy())
    return [G for row in buckets.values() for G in row]

def graphs9():
    E={p:i for i,p in enumerate(C(range(9),2),1)}
    clauses=[[E[a,e],E[b,e],E[b,d],E[c,d]] for a,b,c,d,e in C(range(9),5)]
    clauses.extend([-E[p] for p in C(q,2)] for q in C(range(9),3))
    with Glucose4(bootstrap_with=clauses) as s:
        while s.solve():
            m=set(s.get_model())
            G=nx.Graph()
            G.add_nodes_from(range(9))
            G.add_edges_from(p for p,v in E.items() if v in m)
            s.add_clause([-v if v in m else v for v in E.values()])
            yield G

def graphsB(b):
    pairs=list(C(range(b),2))
    for mask in range(1<<len(pairs)):
        G=nx.Graph()
        G.add_nodes_from(range(b))
        G.add_edges_from(p for i,p in enumerate(pairs) if mask>>i&1)
        # A red K4 is forbidden, as is a blue K4 (it extends by v).
        if any(sum(G.has_edge(i,j) for i,j in C(q,2)) in (0,6)
               for q in C(range(b),4)):
            continue
        yield G

As=representatives(graphs9())
print("unordered red-neighbourhood types on 9:",len(As),
      "by internal blue edges:",dict(sorted(Counter(36-G.number_of_edges() for G in As).items())),flush=True)

# Exact cross-edge feasibility for fixed unordered A,B. Variables are BLUE.
# In addition to both forbidden unordered cliques and the global edge
# budget, require each vertex to have red degree <=9 and impose the
# AP5 peeling bound on each vertex deletion. These conditions are all
# necessary, not sufficient, for a true ordered right tile.
def local_instance(A,B,budget):
    b=len(B)
    n=10+b
    x=lambda i,j: 1+i*b+j
    top=9*b
    ca=36-A.number_of_edges()
    cb=b*(b-1)//2-B.number_of_edges()
    limit=budget-b-ca-cb
    if limit<0:
        return None
    clauses=[]
    def atmost(ls,k):
        nonlocal top
        if k<0:
            clauses.append([])
        elif k<len(ls):
            enc=CardEnc.atmost(ls,bound=k,top_id=top,encoding=EncType.seqcounter)
            top=max(top,enc.nv)
            clauses.extend(enc.clauses)
    def atleast(ls,k):
        atmost([-i for i in ls],len(ls)-k)
    rows=[[x(i,j) for j in B] for i in A]
    cols=[[x(i,j) for i in A] for j in B]
    ds=n-10
    ra=[max(0,ds-(8-A.degree(i))) for i in A]
    rb=[max(0,ds-(b-B.degree(j))) for j in B]
    if max(sum(ra),sum(rb))>limit:
        return None
    for i in A:
        atleast(rows[i],ra[i])
    for j in B:
        atleast(cols[j],rb[j])
    atmost(sum(rows,[]),limit)
    for k,color in ((4,True),(5,False)):
        for t in range(1,k):
            for U in C(A,t):
                if not all(A.has_edge(*p)==color for p in C(U,2)):
                    continue
                for W in C(B,k-t):
                    if all(B.has_edge(*p)==color for p in C(W,2)):
                        clauses.append([(1 if color else -1)*x(i,j) for i in U for j in W])

    # In any red neighbourhood on 9 vertices the BLUE edge count belongs
    # to the observed range. In smaller red neighbourhoods use only the
    # order-independent consequence: every red edge has <=4 common red
    # neighbours (they must form a blue clique).
    for i,h in A.edges():
        fixed=1+len(set(A[i])&set(A[h]))  # includes the pivot v
        common=[]
        for j in B:
            top+=1
            clauses.append([x(i,j),x(h,j),top])
            common.append(top)
        atmost(common,4-fixed)
    for j,h in B.edges():
        fixed=len(set(B[j])&set(B[h]))
        common=[]
        for i in A:
            top+=1
            clauses.append([x(i,j),x(i,h),top])
            common.append(top)
        atmost(common,4-fixed)
    # A red cross edge also has <=4 common red neighbours. Its common
    # neighbours are individual red cross literals rather than products.
    for i in A:
        for j in B:
            ls=[-x(h,j) for h in A[i]]+[-x(i,k) for k in B[j]]
            if len(ls)>4:
                for q in C(ls,5):
                    clauses.append([x(i,j)]+[-z for z in q])
    # Each vertex-deletion has at most 3*(n-1)-6 blue edges.
    for i in A:
        atmost([x(h,j) for h in A if h!=i for j in B],
               3*(n-1)-6-(b+ca+cb-(8-A.degree(i))))
    for j in B:
        atmost([x(i,k) for i in A for k in B if k!=j],
               3*(n-1)-6-(b+ca+cb-(b-B.degree(j))))
    return clauses

# Extract a concrete residual graph, then test ALL its orders by a
# prefix DP. Future AP5 checks depend on the used vertices and on which
# of them have started a blue triple b<c<d with bd,cd blue.
def ordered_witness(G):
    n=len(G)
    full=(1<<n)-1
    blue=[sum(1<<j for j in range(n) if i!=j and not G.has_edge(i,j)) for i in range(n)]
    # For each ordered prefix, a new column must not contain a started
    # vertex preceded by another blue neighbour. Keep prefix order for
    # that test. For a common unordered mask X, two orders can differ.
    nodes=0
    def visit(P,U,started):
        nonlocal nodes
        nodes+=1
        if U==full:
            return P
        free=full^U
        while free:
            bit=free&-free
            free^=bit
            j=bit.bit_length()-1
            ns=blue[j]&U
            if ns:
                first=next(i for i in P if ns>>i&1)
                if (ns^(1<<first))&started:
                    continue
                last=next(i for i in reversed(P) if ns>>i&1)
                new=started|(ns^(1<<last))
            else:
                new=started
            ans=visit(P+(j,),U|bit,new)
            if ans is not None:
                return ans
        return None
    # Only use on request; the necessary local-type tests do not need
    # a search over orders to return rigorous UNSAT exclusions.
    return visit((),0,0),nodes

end=monotonic()+195
for b,budgets in ((5,[39]),(4,[31,32,33,34])):
    Bs=representatives(graphsB(b))
    print("B size/types:",b,len(Bs),flush=True)
    for budget in budgets:
        if monotonic()>end:
            break
        outcomes=Counter()
        surviving=Counter()
        example=None
        for ai,A in enumerate(As):
            for bi,B in enumerate(Bs):
                if monotonic()>end:
                    outcomes["not attempted"]+=1
                    continue
                clauses=local_instance(A,B,budget)
                if clauses is None:
                    outcomes["degree/edge arithmetic"]+=1
                    continue
                with Minisat22(bootstrap_with=clauses) as s:
                    s.conf_budget(18000)
                    val=s.solve_limited()
                    outcomes[str(val)]+=1
                    if val:
                        surviving[(36-A.number_of_edges(),b*(b-1)//2-B.number_of_edges())]+=1
                        if example is None:
                            m=set(s.get_model())
                            G=nx.Graph()
                            G.add_nodes_from(range(10+b))
                            G.add_edges_from((0,1+i) for i in A)
                            G.add_edges_from((1+i,1+h) for i,h in A.edges())
                            G.add_edges_from((10+j,10+h) for j,h in B.edges())
                            G.add_edges_from((1+i,10+j) for i in A for j in B if 1+i*b+j not in m)
                            example=hex(sum(1<<k for k,p in enumerate(C(range(10+b),2)) if G.has_edge(*p)))
        print("n,budget",10+b,budget,"type outcomes",dict(outcomes),
              "surviving types by (blue A,blue B)",dict(sorted(surviving.items())),
              "first unordered residual mask",example,flush=True)
```
