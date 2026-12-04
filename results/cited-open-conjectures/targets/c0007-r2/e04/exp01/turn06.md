```python
from itertools import combinations as C
from collections import Counter
from functools import cache
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from time import monotonic

# Strengthen the rooted 12+12+1 exclusion: drop ALL conditions on the four
# distinguished roots. If the relaxation is impossible, every red edge in
# ANY 12-vertex common-red side must collectively see >=2 distinct external
# blue neighbours (one or zero would leave another triangle-free 12-side).
cores = [int(x,16) for x in (
    '55295ebb415c780','55295ebbc11c780','55295ebbc15c780',
    '5aa8aaafc156780','115295ebba15c680')]
V=range(12)
E=list(C(V,2))
F=(1<<12)-1
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

states=[]
for ix,core in enumerate(cores):
    G=nx.empty_graph(12)
    G.add_edges_from(e for i,e in enumerate(E) if core>>i&1)
    N=[sum(1<<j for j in G[i]) for i in V]
    deg=[n.bit_count() for n in N]
    aut=list(GraphMatcher(G,G).isomorphisms_iter())
    @cache
    def alpha(S):
        if not S: return 0
        b=S&-S
        return max(alpha(S-b),1+alpha((S-b)&~N[b.bit_length()-1]))
    seen=set()
    for m in range(4096):  # z's blue neighbours, unrestricted as to order
        if m in seen: continue
        vs=tuple(bits(m))
        seen.update(sum(1<<p[i] for i in vs) for p in aut)
        if alpha(m)>=5: continue  # blue K6 with z
        S=F^m
        n=S.bit_count()
        tau=n-alpha(S)
        edges=tuple((u,v) for u,v in G.edges if S>>u&1 and S>>v&1)
        base=tuple(max(0,7-(11-deg[v]+(m>>v&1))) for v in V)
        surplus=sum(max(0,11-deg[v]+(m>>v&1)-7) for v in V)
        if surplus>5: continue
        # The degrees into opposite red-to-z vertices must sum to at least
        # tau(opposite) at the endpoints of every red edge in S.
        @cache
        def lb(w,t):
            total=sum(w)
            if total>9: return 10
            gap,i,j=max(((t-w[i]-w[j],i,j) for i,j in edges),default=(0,0,0))
            if gap<=0: return total
            if gap+total>9: return 10
            vals=[]
            for h in range(gap+1):
                q=list(w); q[i]+=h; q[j]+=gap-h
                vals.append(lb(tuple(q),t))
            return min(vals)
        lower=tuple(lb(base,t) for t in range(8))
        lb.cache_clear()
        assert tau<=7
        states.append((ix,m,66-core.bit_count(),len(vs),tau,base,surplus,edges,lower))
    print("core",ix,"unrestricted marked side states",sum(s[0]==ix for s in states),flush=True)

# For passing pairs solve the actual rectangular edge-hitting constraints:
# each red edge on each side must not form a red K5 with z and the other edge.
# Allow all cross edges, and use only their upper budget. Thus UNSAT is sound.
def cross_sat(x,y,c):
    def v(i,j): return 1+12*i+j
    cnf=[[v(i,j),v(i,l),v(k,j),v(k,l)]
         for i,k in x[7] for j,l in y[7]]
    top=144
    for side,st in enumerate((x,y)):
        for i,k in enumerate(st[5]):
            if k:
                ls=[v(i,j) if side==0 else v(j,i) for j in V]
                assert k==1
                cnf.append(ls)
    card=CardEnc.atmost(list(range(1,145)),bound=c,top_id=top,encoding=EncType.seqcounter)
    with Solver(name='g4',bootstrap_with=cnf+card.clauses) as s:
        return s.solve()

start=monotonic()
counts=Counter()
passes=[]
for i,x in enumerate(states):
    for j in range(i+1):
        y=states[j]
        dz=x[3]+y[3]
        if not 7<=dz<=12: continue
        for b in (88,89,90):
            c=b-x[2]-y[2]-dz
            if c<max(x[8][y[4]],y[8][x[4]]): continue
            if x[6]+y[6]+dz-7>2*b-175: continue
            if min(2*x[2]+x[3]+c,2*y[2]+y[3]+c)<84: continue
            counts[b]+=1
            passes.append((i,j,b,c))
print("unordered side-state pairs passing integer bounds by blue count:",dict(counts),flush=True)
ans=Counter()
memo={}
for i,j,b,c in passes:
    if monotonic()-start>215: break
    key=(i,j,c)
    if key not in memo:
        memo[key]=cross_sat(states[i],states[j],c)
    ans[b,memo[key]]+=1
print("exact cross constraints (blue total, SAT):",dict(ans),
      "untested",len(passes)-sum(ans.values()),flush=True)
for (i,j,c),ok in memo.items():
    if ok:
        print("first relaxation survivor (core, z-blue mask) pairs and cross budget:",
              (states[i][0],hex(states[i][1])),(states[j][0],hex(states[j][1])),c)
        break
```
