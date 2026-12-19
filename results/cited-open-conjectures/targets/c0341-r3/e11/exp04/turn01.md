```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="ico_turns_"))
src = r'''
import itertools as it, collections, time, json
from pathlib import Path
import networkx as nx
from pysat.solvers import Solver
from pysat.card import ITotalizer
from pysat.formula import IDPool

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
eid = {e:i for i,e in enumerate(E)}
def edge(u,v): return eid[tuple(sorted((u,v)))]
# The induced neighbor cycle gives the five consecutive pairs, independent of reflection.
blocks = [(v,a,b) for v in range(12) for a,b in it.combinations(sorted(G[v]),2) if G.has_edge(a,b)]
assert len(blocks)==60
def shortcycles():
    out = {}
    def go(p,d):
        v=p[-1]
        for u in G[v]:
            h=d+L[edge(v,u)]
            if h>7: continue
            if u==p[0] and len(p)>=3 and h%2 and p[1]<v: out[tuple(p)]=h
            if u>p[0] and u not in p and h<7: go(p+[u],h)
    for v in G: go([v],0)
    return out
cy=shortcycles()
assert set(cy.values())=={7}
cycles=sorted(cy)
# Action IDs 1..30 stretch a path; 31..90 split off the corresponding pair.
hits=[]
for C in cycles:
    H={1+edge(C[i-1],v) for i,v in enumerate(C)}
    for j,(v,a,b) in enumerate(blocks):
        if v in C:
            i=C.index(v)
            if len({a,b}&{C[i-1],C[(i+1)%len(C)]})==1: H.add(31+j)
    hits.append(H)
cover=[sum(1<<i for i,H in enumerate(hits) if j in H) for j in range(91)]
ALL=(1<<len(cycles))-1

def census():
    for r in range(1,5):
        h=collections.Counter()
        for vs in it.combinations(range(12),r):
            def rec(i,m):
                if i==r: h[(ALL^m).bit_count()]+=1; return
                for j in range(31+5*vs[i],36+5*vs[i]): rec(i+1,m|cover[j])
            rec(0,0)
        print("split census (r,configurations,min/max unmarked,at min):",
              r,sum(h.values()),(min(h),max(h)),h[min(h)],flush=True)

P=IDPool(start_from=91)
cs=Solver(name="g4")
def var(key): return P.id(key)
def clause(c): cs.add_clause(list(c))
def exactly3(A):
    for I in it.combinations(A,4): clause(-i for i in I)
    for I in it.combinations(A,5): clause(I)
def path(A,B,l,gate=0):
    q=l//2
    if q>=3: return
    for I in it.combinations(range(7),q+1):
        clause(([gate] if gate else [])+[-A[i] for i in I]+
               [(-B[i] if l%2 else B[i]) for i in I])
X=[[var(('x',v,i)) for i in range(7)] for v in range(12)]
Y=[[var(('y',v,i)) for i in range(7)] for v in range(12)]
for v in range(12):
    exactly3(X[v]); exactly3(Y[v]); path(X[v],Y[v],2)
    for a,b in it.combinations(range(31+5*v,36+5*v),2): clause([-a,-b])
# Canonicalize color permutations by sorting the 7 incidence columns lexicographically.
for i in range(6):
    eq=None
    for j,row in enumerate(X+Y):
        a,b=row[i:i+2]
        prefix=[] if eq is None else [-eq]
        clause(prefix+[a,-b])
        ne=var(('prefix',i,j))
        clause(prefix+[-a,-b,ne]); clause(prefix+[a,b,ne])
        eq=ne
port={}
for v in range(12):
    for u in G[v]:
        gates=[31+j for j,(w,a,b) in enumerate(blocks) if w==v and u in (a,b)]
        B=[var(('p',v,u,i)) for i in range(7)]
        port[v,u]=B
        for p,x,y in zip(B,X[v],Y[v]):
            clause(gates+[-p,x]); clause(gates+[p,-x])
            for s in gates:
                clause([-s,-p,y]); clause([-s,p,-y])
for j,(u,v) in enumerate(E,1):
    path(port[u,v],port[v,u],L[j-1],j)
    path(port[u,v],port[v,u],L[j-1]+2)

def model_masks(rows,positive):
    return [sum(1<<i for i,a in enumerate(row) if a in positive) for row in rows]
def bad(a,b,l):
    return ((a&b) if l%2 else (a&~b)).bit_count()>l//2
def check(actions,x,y):
    assert all(a.bit_count()==3 for a in x+y)
    Z={(v,u):x[v] for u,v in E for v,u in ((u,v),(v,u))}
    for j in actions:
        if j>30:
            v,a,b=blocks[j-31]
            assert not bad(x[v],y[v],2)
            Z[v,a]=Z[v,b]=y[v]
    return all(not bad(Z[u,v],Z[v,u],L[i]+2*((i+1) in actions)) for i,(u,v) in enumerate(E))
def color(A):
    if not cs.solve(assumptions=[-i for i in range(1,91) if i not in A]): return None
    pos=set(i for i in cs.get_model() if i>0)
    x,y=model_masks(X,pos),model_masks(Y,pos)
    U=pos.intersection(A)
    assert check(U,x,y)
    for a in sorted(U):
        if check(U-{a},x,y): U.remove(a)
    return U,x,y

def master():
    m=Solver(name='g4')
    for H in hits: m.add_clause(sorted(H))
    for v in range(12):
        for a,b in it.combinations(range(31+5*v,36+5*v),2): m.add_clause([-a,-b])
    tot=ITotalizer(lits=list(range(31,91)),ubound=4,top_id=90)
    m.append_formula(tot.cnf.clauses)
    return m,tot
def minimal(A):
    A=set(A)
    for j in sorted(A): # minimize stretches first, then discard redundant splits
        m=0
        for i in A-{j}: m|=cover[i]
        if m==ALL: A.remove(j)
    return A
def describe(A):
    return (sorted(blocks[i-31] for i in A if i>30), sorted(i-1 for i in A if i<=30))

def run(directory,seconds=185):
    file=Path(directory)/'certs.jsonl'
    m,tot=master()
    old=0
    if file.exists():
        for ln in file.read_text().splitlines():
            U,x,y=json.loads(ln)
            assert check(set(U),x,y)
            m.add_clause([-a for a in U]); old+=1
    end=time.monotonic()+seconds
    n=0; hist=collections.Counter()
    with file.open('a') as f:
        for r in range(1,5):
            while time.monotonic()<end:
                if not m.solve(assumptions=[-tot.rhs[r]]):
                    print("EXHAUSTED all repairs with at most",r,"splits; supports",old+n,flush=True)
                    break
                A=minimal(i for i in m.get_model() if 1<=i<=90)
                assert all(A&H for H in hits)
                ans=color(A)
                if ans is None:
                    print("UNSCALED SURVIVOR",describe(A),"action ids",sorted(A),flush=True)
                    return
                U,x,y=ans
                # Deletion of a permitted action followed by recoloring can shrink the certificate.
                for a in sorted(U):
                    if a in U:
                        small=color(U-{a})
                        if small is not None: U,x,y=small
                assert U<=A and check(U,x,y)
                f.write(json.dumps([sorted(U),x,y])+'\n')
                m.add_clause([-a for a in U])
                hist[len(U)]+=1; n+=1
                if n in (1,25,100,500,2000):
                    f.flush()
                    print("supports",n,"layer",r,"example repair",describe(A),
                          "sufficient subprofile",describe(U),flush=True)
            else:
                print("TIME BUDGET, incomplete layer",r,flush=True)
                break
    print("new checked coloring supports by size",sorted(hist.items()),flush=True)
'''
(work/"splitlab.py").write_text(src)
sys.path.insert(0,str(work))
import splitlab as s
print("workspace",work,"seven-cycles",len(s.cy),"length histogram",
      dict(s.collections.Counter(map(len,s.cy))),flush=True)
s.census()
s.run(work)
```
