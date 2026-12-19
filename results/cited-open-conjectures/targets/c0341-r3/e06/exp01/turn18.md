```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# For a ternary vertex partition, spend three colors on its three classes,
# one per terminal. The remaining four-color measure consists of two-color
# sets: each uses a signed direction, with distance 0, 1, or 2 according
# as two directions coincide, have different axes, or are opposite.
# Arbitrarily many axes are realized exactly using equiprobable bit strings.
start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
aut=np.array([[ix[tuple(sorted((f[u],f[v])))] for u,v in E]
              for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
cycles=[]
def dfs(s,path):
    for w in G[path[-1]]:
        if w==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+(s,))))
        elif w>s and w not in path and len(path)<7: dfs(s,path+(w,))
for v in G: dfs(v,(v,))
cycles.sort(key=len)
def pats(n,left=7,c=()):
    if not n:
        if sum(c)%2: yield tuple((9-z)//2 if z%2 else z//2 for z in c)
        return
    for z in range(1,left-n+2): yield from pats(n-1,left-z,c+(z,))
def lit(e,p):return 4*e+p
base=[]
for e in range(30):
    ls=[lit(e,q) for q in (1,2,3,4)]
    base.append(ls)
    base.extend([-a,-b] for a,b in it.combinations(ls,2))
pt={h:list(pats(h)) for h in range(3,8)}
for c in cycles:
    base.extend([-lit(e,q) for e,q in zip(c,s)] for s in pt[len(c)])

def jobs(t):
    seen=set()
    for f in it.combinations(range(30),t):
        if f in seen:continue
        ims=aut[:,f]
        seen.update(tuple(sorted(a)) for a in ims.tolist())
        if any(set(c)<=set(f) for c in cycles[:20]):continue
        stab=aut[np.all(np.sort(ims,axis=1)==f,axis=1)]
        defects=set()
        for c in cycles:
            if len(c)>t+2:break
            extra=[e for e in c if e not in f]
            if len(extra)>2:continue
            for z in it.product(range(1,4),repeat=len(extra)):
                for s in it.product((0,1),repeat=len(z)):
                    h=len(c)-len(extra)+sum(s)
                    cost=sum(8-2*p if a else 2*p for p,a in zip(z,s))
                    if h%2 and cost<6 and h+cost>=9:
                        defects.add(min(tuple(sorted((int(a[e]),p) for e,p in zip(extra,z)))
                                        for a in stab))
        for z in sorted(defects):yield f,z

rng=np.random.default_rng(58732)
def valid(p,c,certificate=False):
    # Costs for an even and an odd route after removing the asymmetric part,
    # scaled by 2. A zero route identifies (or negates) its endpoint axes.
    g=[[] for _ in range(12)]
    one=[]
    for e,(u,v) in enumerate(E):
        x=int(c[u]!=c[v])
        for sign,l in ((0,p[e]-x),(1,3-p[e]+x)):
            if l<0:return False
            if l==0:
                g[u].append((v,sign));g[v].append((u,sign))
            elif l==1:
                one.append((u,v,sign))
    pot=[None]*12
    for v in range(12):
        if pot[v] is not None:continue
        pot[v]=(v,0);stack=[v]
        while stack:
            a=stack.pop()
            for b,d in g[a]:
                q=(v,pot[a][1]^d)
                if pot[b] is None: pot[b]=q;stack.append(b)
                elif pot[b]!=q:return False
    if any(pot[u][0]==pot[v][0] and pot[u][1]^pot[v][1]!=s for u,v,s in one):
        return False
    if certificate:
        for (u,v),q in zip(E,p):
            d=(int(c[u]!=c[v])+
               (1 if pot[u][0]!=pot[v][0] else 2*(pot[u][1]^pot[v][1])))
            assert q-1<=d<=q
    return True

def impose_failure(s,top,dom,c):
    # An inconsistent zero component, or one wrong unit-cost constraint
    # inside it, is exactly an odd signed Eulerian subset costing <=1.
    def new():
        nonlocal top
        top+=1
        return top
    def parity(xs,b):
        if not xs:
            if b:s.add_clause([])
            return
        a=xs[0]
        for x in xs[1:]:
            y=new()
            for u,v in it.product((0,1),repeat=2):
                s.add_clause([(-a if u else a),(-x if v else x),
                              (y if u^v else -y)])
            a=y
        s.add_clause([a if b else -a])
    incident=[[] for _ in range(12)]
    odd=[];cost=[]
    for e,(u,v) in enumerate(E):
        diff=int(c[u]!=c[v])
        for sign in (0,1):
            ls=[(p,3-p+diff if sign else p-diff) for p in dom[e]]
            assert min(k for p,k in ls)>=0
            if min(k for p,k in ls)>1:continue
            a=new()
            incident[u].append(a);incident[v].append(a)
            if sign:odd.append(a)
            unit=None
            for p,k in ls:
                if k==1:
                    if unit is None:unit=new();cost.append(unit)
                    s.add_clause([-a,-lit(e,p),unit])
                elif k>1:s.add_clause([-a,-lit(e,p)])
    for inc in incident:parity(inc,0)
    parity(odd,1)
    if len(cost)>1:
        cnf=CardEnc.atmost(cost,bound=1,top_id=top,encoding=EncType.seqcounter)
        top=cnf.nv
        for row in cnf:s.add_clause(row)
    return top

def run(f,z,deadline):
    with Solver(name="g4",bootstrap_with=base) as s:
        for e in range(30):s.add_clause([lit(e,4) if e in f else -lit(e,4)])
        for e,p in z:s.add_clause([lit(e,p)])
        if not s.solve():return "ineligible",0,None
        dom=[tuple(p for p in range(1,5) if s.solve(assumptions=[lit(e,p)]))
             for e in range(30)]
        for e,ps in enumerate(dom):
            for q in set(range(1,5))-set(ps):s.add_clause([-lit(e,q)])
        top=120
        count=0
        while time.monotonic()<deadline:
            # Conflict-limited solves keep an unusually difficult UNSAT
            # branch from exhausting the entire experiment.
            s.conf_budget(18000)
            res=s.solve_limited()
            if res is None:return "SAT budget",count,None
            if not res:return "all profiles fractionally certified",count,None
            model=set(s.get_model())
            p=tuple(next(q for q in dom[e] if lit(e,q) in model) for e in range(30))
            found=None
            for tries in range(3000):
                c=tuple(map(int,rng.integers(3,size=12)))
                if not any(c[E[e][0]]==c[E[e][1]] for e in f) and valid(p,c,True):
                    found=c;break
            if found is None:
                # Cover all ternary partitions up to palette permutation.
                def visit(a,m):
                    if len(a)==12:
                        if valid(p,a,True):yield a
                        return
                    v=len(a)
                    for b in range(min(2,m+1)+1):
                        if not any(E[e][1]==v and a[E[e][0]]==b for e in f):
                            yield from visit(a+(b,),max(m,b))
                found=next(visit((0,),0),None)
            if found is None:return "requires another palette family",count,p
            top=impose_failure(s,top,dom,found)
            count+=1
        return "time budget",count,None

for t in (3,4):
    js=list(jobs(t))
    stats=Counter();cuts=Counter();examples=[]
    for f,z in js:
        if time.monotonic()-start>229:break
        state,num,p=run(f,z,min(start+230,time.monotonic()+14))
        stats[state]+=1;cuts[state]+=num
        if p is not None and len(examples)<3:examples.append((f,z,"".join(map(str,p))))
        if sum(stats.values())<=3:
            print("conditioned skeleton",f,z,state,"partitions",num,flush=True)
    print("unit count",t,"conditioned jobs",len(js),"outcomes",dict(stats),
          "verified partition cuts",dict(cuts),"first restricted failures",examples,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>229:break
```
