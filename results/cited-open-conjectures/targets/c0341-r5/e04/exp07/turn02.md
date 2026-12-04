```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

def subdiv(n, paths):
    G = nx.empty_graph(n)
    for u,v,d in paths:
        a = len(G)
        nx.add_path(G,[u,*range(a,a+d-1),v])
    return G

P = subdiv(6,[(0,1,3),(0,2,3),(0,3,3),(1,2,3),(1,4,2),
             (2,5,2),(3,4,1),(3,5,1),(4,5,2)])
N = subdiv(4,[(0,1,7),(2,3,7),(0,2,1),(0,3,1),(1,2,1),(1,3,1)])
D = [tuple((a+s*i)%9 for i in range(9)) for a in range(9) for s in (1,-1)]
def rims(G):
    ok,e = nx.check_planarity(G)
    assert ok
    seen = set()
    fs = [e.traverse_face(u,v,seen) for u in e for v in e[u] if (u,v) not in seen]
    return sorted(min(tuple(f[i] for i in p) for p in D) for f in fs if len(f)==9)

K = [sum(1<<i for i in s) for s in combinations(range(7),3)]
neigh = {a:[b for b in K if not a&b] for a in K}
def independent9(m):
    return not (m & ((m<<1)|(m>>8)))
T = [m for m in range(512) if m.bit_count()==3 and independent9(m)]
Q4 = [m for m in range(512) if m.bit_count()==4 and independent9(m)]
def missed(m):
    return [i for i in range(9) if not ((m>>i | m>>((i+1)%9))&1)]
four = {missed(m)[0]:m for m in Q4}
def template(t):
    # Nine rim edges each miss one color. Each color misses a positive odd
    # number of edges; hence six miss one each and one misses three.
    traces = [t]+[four[i] for i in range(9) if i not in missed(t)]
    vals = [sum(1<<c for c,m in enumerate(traces) if m>>j&1) for j in range(9)]
    assert len(traces)==7 and all(a in K and not a&vals[(j+1)%9] for j,a in enumerate(vals))
    return vals
templates = {t:template(t) for t in T}
def exceptional(vals):
    ms = [sum(((v>>c)&1)<<i for i,v in enumerate(vals)) for c in range(7)]
    exc = [m for m in ms if m.bit_count()==3]
    assert len(exc)==1 and exc[0] in templates
    return exc[0]

def profiles(G,fs):
    n = len(G)
    fixed = set(fs[0]); order = []
    while len(fixed)<n:
        v=max((v for v in G if v not in fixed),
              key=lambda v:(len(fixed.intersection(G[v])),G.degree(v),-v))
        ns=sorted(fixed.intersection(G[v]))
        assert ns
        order.append((v,ns)); fixed.add(v)
    vals=[0]*n
    result=set()
    def dfs(j):
        if j==len(order):
            result.add(tuple(exceptional([vals[v] for v in f]) for f in fs))
            return
        v,ns=order[j]
        forbid=0
        for u in ns[1:]: forbid |= vals[u]
        for a in neigh[vals[ns[0]]]:
            if not a&forbid:
                vals[v]=a; dfs(j+1)
    for row in templates.values():
        for v,a in zip(fs[0],row): vals[v]=a
        dfs(0)
    return sorted(result)

pieces={}
for name,G in [('P',P),('N',N)]:
    fs=rims(G); rows=profiles(G,fs)
    pieces[name]=(fs,rows)
    print(name,"rims",fs,"joint profiles",len(rows),
          "single-rim domain sizes",[len({r[i] for r in rows}) for i in range(len(fs))],flush=True)

def portkey(vals):
    return tuple(sorted(sum(((x>>c)&1)<<i for i,x in enumerate(vals)) for c in range(7)))
def move(m,p):
    return sum(1<<p[i] for i in range(9) if m>>i&1)
rimlib={}; portlib={}
for name,(fs,rows) in pieces.items():
    for i,f in enumerate(fs):
        allowed={r[i] for r in rows}
        for perm in D:
            tag=(name,i,perm[0],(perm[1]-perm[0])%9)
            rimlib.setdefault(frozenset(move(m,perm) for m in allowed),tag)
            portlib.setdefault(frozenset(portkey([templates[m][perm[j]] for j in (0,3,6)])
                                         for m in allowed),tag)
def minimal(lib):
    return {d:t for d,t in lib.items() if not any(q<d for q in lib)}
print("distinct rim/port domains",len(rimlib),len(portlib),
      "minimal sizes",Counter(map(len,minimal(rimlib))),Counter(map(len,minimal(portlib))),flush=True)

def test(label,rows,lib):
    # A row is a single simultaneous hub coloring. Each leaf can relabel its
    # seven colors independently once its complete interface type matches.
    items=list(minimal(lib).items())
    slots=len(rows[0]); idx=[]
    for i in range(slots):
        codes={}
        for j,r in enumerate(rows):
            codes[r[i]]=codes.get(r[i],0)|(1<<j)
        idx.append([sum(b for a,b in codes.items() if a in d) for d,t in items])
    hist=Counter(); failed=[]; best=[len(rows)+1,None]
    def visit(i,live,choice):
        if not live:
            hist[0]+=len(items)**(slots-i)
            if len(failed)<4:
                failed.append([items[j][1] for j in choice+[0]*(slots-i)])
            return
        if i==slots:
            score=live.bit_count(); hist[score]+=1
            if score<best[0]: best[:]=[score,[items[j][1] for j in choice]]
            return
        for j,good in enumerate(idx[i]):
            visit(i+1,live&good,choice+[j])
    visit(0,(1<<len(rows))-1,[])
    print(label,"minimal-domain assignments",sum(hist.values()),"without (7:3)",hist[0],
          "min positive compatible rows",best,"first failures",failed,flush=True)

for name,(fs,rows) in pieces.items():
    test(name+" filled on every 9-face",rows,rimlib)

faces=list(combinations(range(4),3))
cornerrows=set()
for b,c,d in product(K,repeat=3):
    vals=(7,b,c,d)
    cornerrows.add(tuple(portkey([vals[i] for i in f]) for f in faces))
print("four-corner simultaneous profile rows",len(cornerrows),"face order",faces,flush=True)
test("four tiles (only the ports identified)",sorted(cornerrows),portlib)
```
