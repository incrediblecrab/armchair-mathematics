```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb, prod
from time import monotonic
import networkx as nx

def f(n):
    return comb(n-4,2) if n>=6 else 0

# Independent profile audit using the BLUE neighbours H of a pivot.
# x_i counts misses from H_i into the pivot's red neighbourhood S.
# Enumerate labelled weight vectors BEFORE taking automorphism orbits.
def profiles(n,d,k,target,caps):
    t=n-d-1
    V=range(t)
    P=list(combinations(V,2))
    res=set()
    for G in nx.graph_atlas_g():
        if len(G)!=t: continue
        E=set(tuple(sorted(q)) for q in G.edges())
        z=len(E)
        m=sum(1<<a for a,q in enumerate(P) if q in E)
        deg=tuple(G.degree(v) for v in V)
        subsets=[(S,sum(q in E for q in combinations(S,2))) for h in range(t+1) for S in combinations(V,h)]
        if any(h==0 and len(S)>=5 for S,h in subsets):continue
        if any(h==comb(k,2) and len(S)==k for S,h in subsets):continue
        aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        for w in caps:
            surplus=d+w+t*d-z-target
            if surplus<0:continue
            for q in combinations_with_replacement(V,surplus):
                x=tuple(a+q.count(i) for i,a in enumerate(deg))
                if max(x)>d:continue
                if any(t0==comb(len(U),2) and len(U)>=2 and len(U)<k and
                       sum(x[i] for i in U)<d-{1:0,2:5,3:12}[k-len(U)]
                       for U,t0 in subsets):continue
                if any(w+t0+len(U)*d-sum(x[i] for i in U)<max(f(d+len(U)),f(d+len(U)+1)-d)
                       for U,t0 in subsets):continue
                res.add((w,m,min(tuple(x[p[i]] for i in V) for p in aut)))
    return sorted(res)

A=profiles(25,18,5,213,range(91,96))
B=profiles(18,12,4,95,(28,29))
print("213 weighted profiles",A,"; 95-edge 18-side with degree-12 pivot",B,flush=True)

# In each 213 profile at least one H-edge xy has x_x+x_y=6.
# Its common W-neighbours form a triangle-free 12-set U: there are
# at least 12, and 13 are impossible. The other six W vertices F
# cannot be independent. If Delta(W)<=11, then
# 95=e(U)+sum_{b in F} d_W(b)-e(F) <=29+6*11-1=94.
# Hence W has a degree-12 pivot and MUST belong to the second list.
for _,m,x in A:
    assert any(m>>j&1 and x[a]+x[b]==6 for j,(a,b) in enumerate(combinations(range(6),2)))

R=[0x55295ebbc1a0570,0x55295ebbc1e0570,0x55295ebbc1e0470,
   0x24c607cfae1c01f0,0x5aa8aaafc156780]
VV=range(12); ALL=4095
P12=list(combinations(VV,2))
P5=list(combinations(range(5),2))
start=monotonic()
status=Counter()
for w,m,x in B:
    he=[q for j,q in enumerate(P5) if m>>j&1]
    htri=[S for S in combinations(range(5),3) if all(q in he for q in combinations(S,2))]
    # Density on S+i. S is this 18-side pivot's own triangle-free
    # 12-neighbourhood. This is a 13-set in the original order.
    print("95-edge rooted profile",w,hex(m),x,"minimum e(S+i)",w+12-max(x),flush=True)
    if w+12-max(x)<36:
        status["profile killed by explicit 13-set"]+=1
        continue
    for h,M in enumerate(R):
        if M.bit_count()!=w:continue
        G=nx.Graph(); G.add_nodes_from(VV)
        G.add_edges_from(q for j,q in enumerate(P12) if M>>j&1)
        adj=[sum(1<<v for v in G[u]) for u in VV]
        ind=[all(not (s>>u&1 and s>>v&1) for u,v in G.edges) for s in range(4096)]
        # x_i missing vertices of S. Two adjacent outsiders must miss
        # a vertex cover of S; three forming a triangle must cover S.
        opts=[[s for s in range(4096) if s.bit_count()==k] for k in x]
        order=sorted(range(5),key=lambda v:(-sum(v in q for q in he),len(opts[v])))
        aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        i0=order[0]
        representatives=set()
        for s in opts[i0]:
            representatives.add(min(sum(1<<p[v] for v in VV if s>>v&1) for p in aut))
        opts[i0]=sorted(representatives)
        N=Counter()
        first={}
        def dfs(D):
            if monotonic()-start>245:return False
            j=len(D)
            if j==5:
                N["complete row patterns"]+=1
                first.setdefault("row pattern",tuple(D[i] for i in range(5)))
                return True
            i=order[j]
            for s in opts[i]:
                if any(not ind[ALL^(s|z)] for a,z in D.items() if tuple(sorted((a,i))) in he):continue
                if any(s|D[a]|D[b]!=ALL for a,b in combinations(D,2) if tuple(sorted((a,b,i))) in htri):continue
                D[i]=s
                if not dfs(D):return False
                del D[i]
            return True
        done=dfs({})
        print("12-side",h,"enumeration complete",done,dict(N),first,flush=True)
        status["fully enumerated leaves" if done else "unfinished leaves"]+=1
print("213 audit",dict(status),flush=True)
```
