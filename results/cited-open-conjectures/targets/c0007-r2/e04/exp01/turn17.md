```python
from itertools import combinations as C, combinations_with_replacement as CW
from collections import Counter, defaultdict
from functools import cache
from time import monotonic
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

# At 211 red edges decorate the whole root template by the three deficit
# units. Enforce consistency under EVERY regular red edge of every common
# side, repeatedly to a fixed point. If the side is N_R(c,d), replacing
# the other two roots does not change any vertex's incidence to c,d.
ts = {
    3:"111122223444458888acf",4:"111122223444458888ade",
    7:"111122223444458889ace",8:"11112222344445888aacd",
    9:"111122223444478889acc",11:"11112222344445889aacc",
    14:"11112222344455888aacc",15:"111122223444568889acc",
    17:"111122224445568889aac"
}
ts={i:tuple(int(c,16) for c in s) for i,s in ts.items()}
start=monotonic()
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def hosts(n):
    gs=[nx.empty_graph(1)]
    for k in range(1,n):
        buckets=defaultdict(list)
        for g in gs:
            A=[sum(1<<w for w in g[v]) for v in range(k)]
            aut=list(GraphMatcher(g,g).isomorphisms_iter()); seen=set()
            for s in range(1,1<<k):
                if s in seen: continue
                q=list(bits(s))
                seen.update(sum(1<<p[v] for v in q) for p in aut)
                if any(not (a&s) for v,a in enumerate(A) if not s>>v&1): continue
                B=[(a&~s)|(1<<k) if s>>v&1 else a for v,a in enumerate(A)]+[s]
                if max(x.bit_count() for x in B)>5: continue
                if any(not (B[u]>>v&1 or B[u]&B[v]) for u,v in C(range(k+1),2)): continue
                if any(all(not (B[u]>>v&1) for u,v in C(T,2)) for T in C(range(k+1),6)): continue
                h=nx.empty_graph(k+1)
                h.add_edges_from((u,v) for u,v in C(range(k+1),2) if B[u]>>v&1)
                key=tuple(sorted(x.bit_count() for x in B))
                if not any(nx.is_isomorphic(h,a) for a in buckets[key]): buckets[key].append(h)
        gs=[h for bucket in buckets.values() for h in bucket]
    return gs

def orderable(N,g):
    n=len(N); full=(1<<n)-1
    order=[]; before=[0]*n; outer=[0]*n
    aut=[tuple(p[i] for i in range(n)) for p in GraphMatcher(g,g).isomorphisms_iter()]
    def dfs(S,later,union,forbid,stab):
        if S==full: return True
        cand=full&~(S|forbid)
        while cand:
            b=cand&-cand; v=b.bit_length()-1
            if len(stab)>1:
                cand &= ~sum(1<<w for w in {p[v] for p in stab})
                sub=[p for p in stab if p[v]==v]
            else: cand-=b; sub=stab
            m=later&N[v]; ban=forbid
            if m:
                c=next(w for w in reversed(order) if m>>w&1)
                for u in bits(before[c]&N[v]): ban|=outer[u]
            before[v]=S; outer[v]=union&N[v]; order.append(v)
            if dfs(S|b,later|(S&N[v]),union|N[v],ban,sub): return True
            order.pop()
        return False
    return dfs(0,0,0,0,aut)

def code(ds):
    return sum(1<<(4*d) for d in ds)
def signature(a,b,c):
    return (min(a,b),max(a,b),c)

states={}
for ti,t in ts.items():
    cnt=Counter(t)
    for Q in CW(range(21),3):
        ds=[0]*21
        for i in Q: ds[i]+=1
        deco=tuple(sorted(zip(t,ds)))
        key=ti,deco
        if key in states: continue
        req=[]
        for i,j in C(range(4),2):
            c,d=sorted(set(range(4))-{i,j})
            a,b=1<<i,1<<j
            ls=[code(ds[w] for w in range(21) if t[w]==m) for m in (a,b,a|b)]
            n=2+cnt[a]+cnt[b]+cnt[a|b]
            rest=[code(ds[w] for w in range(21) if ((t[w]>>c&1)+2*(t[w]>>d&1))==v)
                  for v in (1,2,3)]
            ctx=(n,sum(ls)+2,signature(*rest))
            req.append((ctx,signature(*ls)))
        states[key]=tuple(req)
print("decorated templates before side closure",dict(Counter(k[0] for k in states)),flush=True)

# Generate each possible side from a maximal triangle-free host.
# Transient graphs need not pass the edge degree-sum test. Only use
# hereditary lower bounds on degrees and edge counts when pruning parents.
def records(n,strict_order,deadline):
    pending=hosts(n); seen=defaultdict(list); rec=defaultdict(set)
    floor=(n-4)*(n-5)//2
    count=good=0; checkorders=Counter()
    choices=[]
    for total in range(4):
        for Q in CW(range(n),total):
            ds=[0]*n
            for v in Q: ds[v]+=1
            choices.append((tuple(ds),total,code(ds)))
    while pending:
        if monotonic()>deadline: return None
        g=pending.pop()
        d=tuple(g.degree(i) for i in range(n))
        key=tuple(sorted((d[i],tuple(sorted(d[j] for j in g[i]))) for i in range(n)))
        if any(nx.is_isomorphic(g,h) for h in seen[key]): continue
        seen[key].append(g); count+=1
        edges=list(g.edges)
        if len(edges)>floor:
            for i,j in edges:
                if sum(max(0,n-8-d[v]+int(v in (i,j))) for v in range(n))>3: continue
                h=g.copy(); h.remove_edge(i,j); pending.append(h)
        if n==11 and len(edges)>26: continue
        N=[sum(1<<w for w in g[i]) for i in range(n)]
        allv=(1<<n)-1
        # The local root projections use the red neighbours of each
        # internal root (except its partner), and the vertices blue to both.
        rows=[(i,j,N[i]^(1<<j),N[j]^(1<<i),allv&~(N[i]|N[j])) for i,j in edges]
        bad=tuple((i,j) for i,j in edges if d[i]+d[j]+16-2*n<14-n)
        low=[v for v in range(n) if d[v]<n-8]
        ord_ok=None
        for ds,total,dc in choices:
            if any(d[v]+ds[v]<n-8 for v in low): continue
            if any(not (ds[i] or ds[j]) for i,j in bad): continue
            if any(d[i]+d[j]+ds[i]+ds[j]+16-2*n <
                   25-n-(12 if ds[i] or ds[j] else 10 if total==3 else 11)
                   for i,j in edges): continue
            if ord_ok is None:
                ord_ok=(not strict_order or orderable(tuple(allv^(1<<i)^N[i] for i in range(n)),g))
                checkorders[ord_ok]+=1
            if not ord_ok: break
            weights=[1<<(4*x) for x in ds]
            def group(m): return sum(weights[v] for v in bits(m))
            proj=frozenset(signature(group(a),group(b),group(c))
                           for i,j,a,b,c in rows if not(ds[i] or ds[j]))
            if proj: rec[dc].add(proj); good+=1
    print("n",n,"unordered graphs",count,"order filter",dict(checkorders),
          "feasible marked graphs",good,"distinct projection sets",sum(map(len,rec.values())),
          "seconds",round(monotonic()-start,1),flush=True)
    return rec

cats={}
def close():
    global states
    step=0
    while True:
        targets=defaultdict(set)
        for req in states.values():
            for ctx,s in req:
                if ctx[0] in cats: targets[ctx].add(s)
        support={}
        for ctx,T in targets.items():
            n,dc,rest=ctx
            U=set()
            for R in cats[n].get(dc,()):
                if R<=T: U.update(R)
            support[ctx]=U
        nxt={k:req for k,req in states.items()
             if all(n[0] not in cats or s in support[n] for n,s in req)}
        step+=1
        print("side sizes",sorted(cats),"round",step,"decorated survivors",
              len(nxt),dict(sorted(Counter(k[0] for k in nxt).items())),flush=True)
        if len(nxt)==len(states): return
        states=nxt
        if not states: return

for n,exact in [(11,True),(10,True),(9,True)]:
    xx=records(n,exact,start+258)
    if xx is None:
        print("side size",n,"incomplete; not used for elimination",flush=True)
        break
    cats[n]=xx
    close()
    if not states: break
print("211-red surviving decorations by deficit partition",
      dict(sorted(Counter(tuple(sorted((d for _,d in t if d),reverse=True))
                          for ti,t in states).items())),
      "seconds",round(monotonic()-start,2))
```
