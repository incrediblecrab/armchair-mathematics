```python
import itertools as it
import time
from collections import Counter, deque
from fractions import Fraction as F
from pathlib import Path
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
p = tuple(map(int, "241124313242112111311421111111"))
assert len(p) == len(E) == 30
print("node iteration order", list(G), "equals numeric order", list(G)==list(range(12)), flush=True)

# Independent check on the actual expanded graph, including both paths.
X = nx.Graph()
X.add_nodes_from(range(12))
paths = []
for (u,v),x in zip(E,p):
    for L in (2*x,9-2*x):
        k = len(X)
        path = [u] + list(range(k,k+L-1)) + [v]
        nx.add_path(X,path)
        paths.append(path)
def odd_girth(H):
    best = None
    for s in H:
        start=(s,0); dest=(s,1)
        dist={start:0}; q=deque([start])
        while q:
            u,b=q.popleft()
            if (u,b)==dest:
                best=dist[dest] if best is None else min(best,dist[dest])
                break
            if best is not None and dist[u,b]>=best: continue
            for v in H[u]:
                k=v,1-b
                if k not in dist: dist[k]=dist[u,b]+1; q.append(k)
    return best
print("expanded n,m,planar,odd_girth",len(X),X.number_of_edges(),nx.check_planarity(X)[0],odd_girth(X),flush=True)

# Exact optimum, not just unscaled feasibility. Normalize the surplus a-2b
# to 1. Sx=1 gives every terminal mass (T-1)/2 for T=sum x. Even paths
# bound differing-bit mass; odd paths bound agreeing-bit mass. Maximize T.
K=1<<12
bits=(np.arange(K)[None,:]>>np.arange(12)[:,None])&1
S=1-2*bits
B=np.array([row for u,v in E for row in (bits[u]^bits[v],1-(bits[u]^bits[v]))])
L=np.array([l for x in p for l in (2*x,9-2*x)])
ans=linprog(-np.ones(K),A_eq=S,b_eq=np.ones(12),A_ub=B,b_ub=L,
            bounds=(0,None),method="highs-ds")
assert ans.success,ans.message
def rat(x): return F(float(x)).limit_denominator(10000000)
supp=np.flatnonzero(ans.x>1e-10)
xx=[rat(ans.x[j]) for j in supp]
T=sum(xx)
def dot(a,b): return sum(int(i)*j for i,j in zip(a,b))
assert all(x>0 for x in xx)
assert all(dot(row[supp],xx)==1 for row in S)
assert all(dot(row[supp],xx)<=l for row,l in zip(B,L))
z=[rat(-x) for x in ans.eqlin.marginals]
w=[rat(-x) for x in ans.ineqlin.marginals]
assert min(w)>=0 and sum(z)+dot(L,w)==T
import math
den=math.lcm(*(x.denominator for x in z+w))
Z=[int(x*den) for x in z]; W=[int(x*den) for x in w]
assert min(sum(a*int(row[j]) for a,row in zip(Z,S) if a)+
           sum(a*int(row[j]) for a,row in zip(W,B) if a) for j in range(K))>=den
print("previously flagged profile: exact T",T,"chi_f",2*T/(T-1),"target",F(7,3),flush=True)
d=math.lcm(*(x.denominator for x in xx))
print("primal denominator",d,"mask:numerator",[(int(j),int(v*d)) for j,v in zip(supp,xx)])
print("dual denominator",den,"Z",Z,"nonzero path multipliers",[(i,x) for i,x in enumerate(W) if x],flush=True)

# Check the unscaled CSP separately, using numerical vertex IDs as keys.
M=[x for x in range(128) if x.bit_count()==3]
ALL=(1<<35)-1
R={x:[sum(1<<j for j,b in enumerate(M) if x-1<=3-(a&b).bit_count()<=x)
      for a in M] for x in range(1,5)}
def solve7(p):
    adj={u:[] for u in G}
    for (u,v),x in zip(E,p): adj[u].append((v,R[x])); adj[v].append((u,R[x]))
    def dfs(dom,todo):
        if not todo: return tuple(M[x.bit_length()-1] for x in dom)
        u=min(todo,key=lambda v:dom[v].bit_count())
        cand=dom[u]
        while cand:
            b=cand&-cand; cand-=b; j=b.bit_length()-1
            q=dom.copy(); q[u]=b
            for v,rows in adj[u]:
                q[v]&=rows[j]
                if not q[v]: break
            else:
                sol=dfs(q,todo-{u})
                if sol is not None: return sol
    dom=[ALL]*12; dom[0]=1
    return dfs(dom,set(range(12)))
m=solve7(p)
if m is not None:
    col=dict(enumerate(m))
    for path in paths:
        layers=[{m[path[0]]:None}]
        for _ in path[1:]:
            prev=layers[-1]
            layers.append({b:next(a for a in prev if not a&b) for b in M if any(not a&b for a in prev)})
        b=m[path[-1]]
        for k in range(len(path)-1,0,-1):
            col[path[k]]=b; b=layers[k][b]
        assert b==m[path[0]]
    assert set(col)==set(X) and all(0<a<128 and a.bit_count()==3 for a in col.values())
    assert all(not col[u]&col[v] for u,v in X.edges())
print("verified expanded (7:3) certificate, terminal masks",m,flush=True)

# Continue the obstruction-seed search if the previous source persisted.
# Check every extracted coloring with a separate edge-order implementation.
fn=Path("ico_seed_dp.py")
if T>=7 and fn.is_file():
    ns={}
    exec(compile(fn.read_text(),str(fn),"exec"),ns)
    ns["inc"]=[[(v,ns["edge"](u,v)) for v in G[u]] for u in range(12)]
    assert ns["E"]==E
    assert all(set((u,v))==set(E[i]) for u in range(12) for v,i in ns["inc"][u])
    old=ns["coloring"](p,False)
    print("corrected engine masks",None if old is None else tuple(M[i] for i in old),flush=True)
    assert (old is None)==(m is None)
    seeds=ns["seeds"](4)
    t0=time.monotonic(); total=Counter(); done=[]; unfinished=[]; failure=None
    for j,seed in enumerate(seeds):
        if time.monotonic()-t0>215: break
        H=ns["Engine"](seed,4); start=time.monotonic(); steps=0
        while time.monotonic()-start<5 and time.monotonic()-t0<220:
            if not H.s.solve(): done.append(j); break
            pp=H.profile()
            assert ns["valid"](pp) and pp.count(4)==4
            mv=ns["move"](pp)
            if mv:
                H.cutmove(*mv); total["pair_cuts"]+=1
            else:
                mm=ns["coloring"](pp,True) or ns["coloring"](pp,False)
                if mm is None:
                    assert solve7(pp) is None
                    failure=(j,seed,''.join(map(str,pp))); break
                assert all(x-1<=3-(M[mm[u]]&M[mm[v]]).bit_count()<=x for (u,v),x in zip(E,pp))
                H.learn(pp,mm); total["checked_models"]+=1
            steps+=1
        else: unfinished.append(j)
        H.s.delete()
        if (j+1)%10==0 or failure:
            print("visited",j+1,"done",len(done),dict(total),"elapsed",round(time.monotonic()-t0,1),flush=True)
        if failure: break
    print("four-unit seed IDs exhausted",done,"timed out",unfinished,"totals",dict(total),
          "independently confirmed unscaled failure",failure,flush=True)
```


