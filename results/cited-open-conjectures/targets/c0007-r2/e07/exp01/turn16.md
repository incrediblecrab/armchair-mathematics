```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
from time import monotonic
import networkx as nx

def f(n):
    return comb(n-4,2) if n>=6 else 0

# Audit profile coverage BEFORE examining any particular 18-side.
# The profile generator here includes even H having an independent
# five-set, then records exactly which successive necessary tests cut it.
P6=list(combinations(range(6),2))
stages=Counter()
surv=set()
for H in nx.graph_atlas_g():
    if len(H)!=6: continue
    he=set(tuple(sorted(q)) for q in H.edges)
    hm=sum(1<<k for k,q in enumerate(P6) if q in he)
    if len(he)>8:continue
    sub=[(s,sum(q in he for q in combinations(s,2)))
         for n in range(7) for s in combinations(range(6),n)]
    aut=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    for w in range(91,96):
        slack=w-87-len(he)
        if slack<0:continue
        for q in combinations_with_replacement(range(6),slack):
            x=tuple(H.degree(v)+q.count(v) for v in range(6))
            if any(tuple(x[p[v]] for v in range(6))<x for p in aut):continue
            stages["degree only"]+=1
            if any(sum(x[v] for v in s)<6 for s,t in sub if len(s)==2 and t==1):continue
            stages["also edge bounds"]+=1
            if any(sum(x[v] for v in s)<13 for s,t in sub if len(s)==3 and t==3):continue
            stages["also triangle bounds"]+=1
            if any(sum(x[v] for v in s)<18 for s,t in sub if len(s)==4 and t==6):continue
            if any(len(s)==5 and t==10 for s,t in sub):continue
            stages["all red clique bounds"]+=1
            if any(len(s)==5 and t==0 for s,t in sub):continue
            stages["also blue clique bound"]+=1
            if any(w+t+len(s)*18-sum(x[v] for v in s)<max(f(18+len(s)),f(19+len(s))-18)
                   for s,t in sub):continue
            stages["also subset densities"]+=1
            surv.add((w,hm,x))
print("213 profile audit by stage",dict(stages),"final",sorted(surv),flush=True)

# Every profile has a tight H-edge x_i+x_j=6. Its common red side
# has size 12, so e(W)=95 forces Delta(W)=12 (turn 15). Rebuild ALL
# 18-side graphs from turn 15's two weighted profiles. Their five
# outsiders induce only the red edge 3--4. The first three see the
# whole 12-side S. The last two miss a vertex cover of S, of size 7.
R=0x55295ebbc1e0570
S=range(12)
G=nx.Graph(); G.add_nodes_from(S)
G.add_edges_from(q for j,q in enumerate(combinations(S,2)) if R>>j&1)
aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
def image(mask,p):
    return sum(1<<p[v] for v in S if mask>>v&1)
def choose(mask,k):
    if k<0 or mask.bit_count()<k:return
    a=[v for v in range(mask.bit_length()) if mask>>v&1]
    for q in combinations(a,k):yield sum(1<<v for v in q)
graphs=[]
for k in (2,3):
    kept=set()
    for miss in choose(4095,7):
        if any(not(miss>>a&1 or miss>>b&1) for a,b in G.edges()):continue
        for u in choose(miss,k):
            v=miss^u
            canon=min((image(u,p),image(v,p)) for p in aut)
            if canon in kept:continue
            kept.add(canon)
            rows=(0,0,0,*canon)
            adj=[0]*18
            def red(a,b):
                adj[a]|=1<<b;adj[b]|=1<<a
            for a,b in G.edges():red(a,b)
            for a in S:
                red(a,12)
                for i,M in enumerate(rows):
                    if not M>>a&1:red(a,13+i)
            red(16,17)
            assert sum(v.bit_count() for v in adj)==190
            graphs.append((tuple(adj),canon))
    print("95-edge side ordered miss sizes",k,7-k,"joint orbits",len(kept),flush=True)

start=monotonic()
ALL=(1<<18)-1
tot=Counter(); witness={}
def extend(adj,canon,hm,x):
    he=[q for j,q in enumerate(P6) if hm>>j&1]
    clique=[s for k in (2,3,4) for s in combinations(range(6),k)
            if all(q in he for q in combinations(s,2))]
    tight=[q for q in he if sum(x[v] for v in q)==6]
    assert tight
    # Every tight union is the complement of one of the exhaustive
    # triangle-free 12-sides. Triangle-freeness alone is needed below.
    tightsets=[]
    for M in choose(ALL,6):
        U=ALL^M
        if all(not(adj[a]&adj[b]&U) for a,b in combinations(range(18),2)
               if U>>a&1 and U>>b&1 and adj[a]>>b&1):
            tightsets.append(M)
    dom=[None]*6
    for a,b in tight:
        for i in (a,b):
            allowed={m for M in tightsets for m in choose(M,x[i])}
            dom[i]=allowed if dom[i] is None else dom[i]&allowed
    for i in range(6):
        if dom[i] is None:dom[i]=set(choose(ALL,x[i]))
    tightset=set(tightsets)
    need=sum(1<<a for a in range(18) if adj[a].bit_count()>=12)
    assert all(v.bit_count()<=12 for v in adj)
    edcache={0:0}; trcache={}; cuts=Counter()
    def edges(M):
        if M not in edcache:
            bit=M&-M; rest=M^bit
            edcache[M]=edges(rest)+(adj[bit.bit_length()-1]&rest).bit_count()
        return edcache[M]
    def triangle(M):
        if M not in trcache:
            tmp=M
            while tmp:
                bit=tmp&-tmp;tmp^=bit
                if edges(adj[bit.bit_length()-1]&tmp):
                    trcache[M]=True;break
            else:trcache[M]=False
        return trcache[M]
    def recurse(D,U):
        if monotonic()-start>240:return False
        if len(D)==6:
            if need&~U:return True
            cuts["K5-free degree-capped completions"]+=1
            # Test exactly the 13-set consisting of the seven vertices
            # outside W and the six W vertices missed by a tight edge.
            for a,b in tight:
                F=D[a]|D[b]
                assert F.bit_count()==6
                n=edges(F)+len(he)+42-sum((D[v]&F).bit_count() for v in range(6))
                if n<36:
                    cuts[f"explicit 13-set, {n} red"]+=1
                    witness.setdefault((hm,x), (canon,tuple(D[v] for v in range(6)),a,b,F,n))
                    return True
            cuts["survive designated 13-sets"]+=1
            witness.setdefault(("OPEN",hm,x),(canon,tuple(D[v] for v in range(6))))
            return True
        left=set(range(6))-D.keys()
        i=min(left,key=lambda i:(-sum(i in q and any(v in D for v in q if v!=i) for q in tight),
                                 len(dom[i]),i))
        for M in dom[i]:
            if any((M|D[b if a==i else a]) not in tightset for a,b in tight
                   if i in (a,b) and (b if a==i else a) in D):continue
            D[i]=M
            ok=True
            for s in clique:
                if i not in s or not all(v in D for v in s):continue
                J=ALL
                for v in s:J &= ~D[v]
                if (len(s)==2 and triangle(J)) or (len(s)==3 and edges(J)) or (len(s)==4 and J):
                    ok=False;break
            if ok and not recurse(D,U|M):return False
            del D[i]
        return True
    done=recurse({},0)
    return done,cuts

for w,hm,x in sorted(surv):
    local=Counter();done=0
    for adj,canon in graphs:
        ok,c=extend(adj,canon,hm,x);local.update(c)
        if not ok:break
        done+=1
    print("213 profile",hex(hm),x,"completed 18-side orbits",done,"of",len(graphs),
          "outcomes",dict(local),"example",witness.get((hm,x)),
          "first open",witness.get(("OPEN",hm,x)),flush=True)
    tot.update(local)
    if done!=len(graphs):break
print("213 extension totals",dict(tot),flush=True)
```
