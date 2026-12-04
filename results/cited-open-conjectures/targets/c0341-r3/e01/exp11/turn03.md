```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

rim = ([(x,0) for x in range(4)] + [(4,y) for y in range(4)]
       + [(x,4) for x in range(4,0,-1)] + [(0,y) for y in range(4,0,-1)])
M = [frozenset((t+s)%16 for t in b)
     for b in [(0,5,10,12,14),(0,5,7,12,14)] for s in range(16)]
T = [[rim[t] for t in sorted(m)] for m in M]
rx = [M.index(frozenset((4-t)%16 for t in a)) for a in M]
ry = [M.index(frozenset((12-t)%16 for t in a)) for a in M]
def canon(a):
    choices=[]
    for z in (a,tuple((rx[u],rx[v]) for u,v in reversed(a))):
        for q in (z,tuple((ry[v],ry[u]) for u,v in z)):
            choices.extend(q[j:]+q[:j] for j in range(len(q)))
    return min(choices)
def shift(i,s): return i//16*16+(i+s)%16

# Glue the left seams of several closed cylinders pointwise. A coloring
# on this graph gives compatible strips that can be concatenated freely.
def graph(a,repeats):
    edges=set(); ids={}; hubs=[]
    def vertex(q,x,y):
        key=(0 if x==0 else q,x,y)
        if key not in ids: ids[key]=len(ids)
        return ids[key]
    def edge(u,v):
        assert u!=v
        edges.add((min(u,v),max(u,v)))
    for q,r in enumerate(repeats,1):
        C=len(a)*r; width=4*C
        def v(x,y): return vertex(q,x%width,y)
        for c in range(C):
            X=4*c
            for y in range(8): edge(v(X,y),v(X,y+1))
            for y in (0,4,8):
                for x in range(4): edge(v(X+x,y),v(X+x+1,y))
            for k,t in enumerate(a[c%len(a)]):
                h=v(X+2,4*k+2)
                if c<len(a): hubs.append(h)
                for x,y in T[t]: edge(h,v(X+x,4*k+y))
    return len(ids),sorted(edges),hubs,ids
def oddg(data):
    n,E,H,_=data
    adj=[set() for _ in range(n)]
    for u,v in E: adj[u].add(v); adj[v].add(u)
    best=9
    for h in H:
        layer={h}
        for d in range(1,best):
            layer={v for u in layer for v in adj[u]}
            if d%2 and h in layer:
                best=d; break
    assert best in (3,5,7)
    return best

def color(data,target,budget=4500):
    n,E,_,ids=data
    d=5 if target=="K52" else int(target[1:])
    def var(u,i): return d*u+1+i
    cnf=[]
    for u in range(n):
        X=[var(u,i) for i in range(d)]
        if target=="K52":
            cnf.extend([x for x in X if x!=y] for y in X)
            cnf.extend([-a,-b,-c] for a,b,c in combinations(X,3))
        else:
            cnf.append(X)
            cnf.extend([-x,-y] for x,y in combinations(X,2))
    for u,v in E:
        if target=="K52":
            cnf.extend([-var(u,i),-var(v,i)] for i in range(5))
        else:
            for a,b in ((u,v),(v,u)):
                cnf.extend([-var(a,i),var(b,(i+1)%d),var(b,(i-1)%d)] for i in range(d))
    u,v=ids[0,0,0],ids[0,0,1]
    if target=="K52":
        cnf.extend([[var(u,0)],[var(u,1)],[var(v,2)],[var(v,3)]])
    else:
        cnf.extend([[var(u,0)],[var(v,1)]])
    with Minisat22(bootstrap_with=cnf) as s:
        s.conf_budget(budget)
        res=s.solve_limited()
        if not res: return res
        m=set(s.get_model())
    sets=[]
    for u in range(n):
        X=[i for i in range(d) if var(u,i) in m]
        if target=="K52": assert len(X)==2
        else:
            assert len(X)==1
            X=[(X[0]+2*j)%d for j in range(d//2)]
        sets.append(sum(1<<i for i in X))
    assert all(sets[u]&sets[v]==0 for u,v in E)
    assert all(s.bit_count()==d//2 for s in sets)
    return True

groups=[]
for p,du,dv in [(1,0,0),(2,8,8),(2,0,8),(4,4,4),(4,4,-4)]:
    group=sorted({canon(tuple((shift(u,z*du),shift(v,z*dv)) for z in range(p)))
                  for u,v in product(range(32),repeat=2)})
    groups.append(((p,du,dv),group))
tasks=[(key,g[i]) for i in range(max(len(g) for _,g in groups))
       for key,g in groups if i<len(g)]
start=monotonic(); stats={k:Counter() for k,g in groups}; pending=[]; good=[]
for key,a in tasks:
    if monotonic()-start>225: break
    st=stats[key]; st["seen"]+=1
    # At width >=12 a closed walk of length <=5 has zero winding:
    # each edge lifts to a horizontal displacement of at most 2.
    # Such an odd walk projects to every smaller repeat as well.
    data=graph(a,((3+len(a)-1)//len(a),))
    large=oddg(data)
    if large<7:
        st["all_ineligible"]+=1; continue
    short=graph(a,(1,)); g1=oddg(short)
    g2=oddg(graph(a,(2,))) if len(a)==1 else large
    st["g1="+str(g1)]+=1; st["g2="+str(g2)]+=1
    solved=False
    for lens in [(1,),(2,3)]:
        data=short if lens==(1,) else graph(a,lens)
        if lens==(1,) and g1==3: continue
        for target in ("C5","K52"):
            result=color(data,target)
            if result is None: st["SAT_budget_calls"]+=1
            if result:
                st[str(lens)+target]+=1
                solved=True
                if lens==(2,3) and g1==7: st["r1_unresolved"]+=1
                break
        if solved: break
    if not solved: pending.append((key,a)); st["unresolved"]+=1
    good.append((key,a))
for k,st in stats.items(): print(k,dict(st),flush=True)
print("remaining motifs",len(tasks)-sum(s["seen"] for s in stats.values()),
      "unresolved examples",pending[:5],"seconds",round(monotonic()-start,1),flush=True)

# If time permits, measure how often the same gluing even gives (7:3).
strong={k:Counter() for k,g in groups}
for key,a in good:
    if monotonic()-start>268: break
    st=strong[key]; st["tried"]+=1
    for lens in [(1,),(2,3)]:
        data=graph(a,lens)
        if lens==(1,) and oddg(data)<7: continue
        if color(data,"C7",1500):
            st[str(lens)]+=1; break
for k,st in strong.items(): print("C7",k,dict(st))
```

