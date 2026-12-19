```python
from itertools import product, permutations, combinations, combinations_with_replacement, chain
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import time

# Independent cycle-rooted A,B mask census. Construct the five-set X
# first. The only rule used to complete A x B is mask disjointness.
def profiles():
    out = set()
    for d in list(product(range(2),repeat=5))+list(set(permutations((2,0,0,0,0)))):
        for z in range(sum(d)//2+1):
            for loc in combinations_with_replacement(range(5),sum(d)-2*z):
                s = tuple(loc.count(i) for i in range(5))
                # Solve the five cycle degree equations independently.
                h = [10-d[i]-s[i] for i in range(5)]
                w = [(h[(i-1)%5]+h[(i+1)%5]+h[i]-h[(i+2)%5]-h[(i-2)%5]) for i in range(5)]
                # The expression above is twice w_i.
                assert all(x%2==0 for x in w)
                w = [x//2 for x in w]
                assert all(w[(i-1)%5]+w[(i+1)%5]==h[i] for i in range(5))
                if min(w)<1 or sum(a*b for a,b in zip(w,d))>10: continue
                if any(w[i]+w[(i+2)%5]>10 for i in range(5)): continue
                ways = []
                for p in range(5):
                    for step in (1,-1):
                        ix=[(p+i*step)%5 for i in range(5)]
                        if d[ix[0]] or d[ix[1]]: continue
                        k=tuple((d[j],s[j],w[j]) for j in ix)
                        ways.append((k[0][1]+k[1][1],k))
                assert ways
                out.add((min(ways)[1],z))
    return sorted(out, key=lambda a:(sum(x[0] for x in a[0]),a))

def independent(m, graph):
    return not any((m>>i)&1 and m&g for i,g in enumerate(graph))

Xgraphs=[]
for es in product((0,1),repeat=10):
    X=[0]*5
    for (i,j),v in zip(combinations(range(5),2),es):
        X[i]|=v<<j; X[j]|=v<<i
    if all(independent(nb,X) for nb in X):
        Xgraphs.append((tuple(X),tuple(m for m in range(32) if independent(m,X))))

@lru_cache(None)
def bin_multisets(w,anchor,legal,r):
    out=defaultdict(list)
    if anchor not in legal: return out
    for others in combinations_with_replacement(legal,w-1):
        col=(anchor,)+others
        cnt=tuple(sum((m>>e)&1 for m in col) for e in range(r))
        out[cnt].append(col)
    return out

representatives=[]
def classify(G):
    ty=list(dict.fromkeys(G))
    wt=[G.count(a) for a in ty]
    Q=nx.Graph()
    Q.add_nodes_from((i,{"w":v}) for i,v in enumerate(wt))
    Q.add_edges_from((i,j) for i,j in combinations(range(len(ty)),2) if ty[i]>>G.index(ty[j])&1)
    if any(sum(wt[i] for i in c)>10 for c in nx.find_cliques(nx.complement(Q))): return -1
    for j,(R,_,_) in enumerate(representatives):
        if nx.is_isomorphic(Q,R,node_match=lambda a,b:a["w"]==b["w"]): return j
    representatives.append((Q,sum(m.bit_count() for m in G)//2,tuple(wt)))
    return len(representatives)-1

def search(key,z):
    d,s,w=zip(*key)
    loc=tuple(i for i in range(5) for _ in range(s[i]))+(-1,)*z
    r=len(loc)
    sideA=[e for e,l in enumerate(loc) if l==1]
    sideB=[e for e,l in enumerate(loc) if l==0]
    side=sideA+sideB
    outside=[e for e in range(r) if e not in side]
    # X consists of bin 3 (anchor c3 first) and outside exceptions.
    t=w[3]
    assert t+len(outside)==5
    T=[sum(1<<e for e,l in enumerate(loc) if l==i) for i in range(5)]
    budget=10-sum(a*b for a,b in zip(d,w))
    low=(1<<t)-1
    st=Counter()
    for X,inds in Xgraphs:
        if any(X[x]&low for x in range(t)): continue
        if any(bool(X[0]>>(t+j)&1)!=(loc[e]==3) for j,e in enumerate(outside)): continue
        if any(X[t+j]&low and loc[e] in (2,4) for j,e in enumerate(outside)): continue
        if any((X[t+j]>>(t+k)&1) and loc[e]>=0 and loc[e]==loc[f]
               for (j,e),(k,f) in combinations(enumerate(outside),2)): continue
        # Side exceptions have exactly one marked cycle neighbor (c0 or
        # c1), never c3. Enumerate their entire five-bit masks.
        for scols in product([m for m in inds if not (m&1)],repeat=len(side)):
            M=dict(zip(side,scols)); M.update((e,X[t+j]) for j,e in enumerate(outside))
            sigX=tuple(sum(1<<e for e in range(r) if M[e]>>x&1) for x in range(t))
            if list(sigX[1:])!=sorted(sigX[1:]): continue
            E=[0]*r
            for e,f in combinations(range(r),2):
                if e in outside: on=M[f]>>(t+outside.index(e))&1
                elif f in outside: on=M[e]>>(t+outside.index(f))&1
                else: on=(loc[e]!=loc[f] and not(M[e]&M[f]))
                if on: E[e]|=1<<f; E[f]|=1<<e
            if any(not independent(m,E) for m in (*E,*sigX,*T)): continue
            legal={}; maps={}; idx={}
            for i in (0,2,1,4):
                same,opp=(sideA,sideB) if i in (0,2) else (sideB,sideA)
                mp={}
                for sig in range(1<<r):
                    if not independent(sig,E) or sig&(T[(i-1)%5]|T[(i+1)%5]): continue
                    if any(sig>>e&1 for e in same): continue
                    # A consecutive regular-bin pair has no potential
                    # common neighbor except an exceptional vertex.
                    m=sum(1<<x for x in range(t) if i in (2,4) and not(sig&sigX[x]))
                    m+=sum(1<<(t+j) for j,e in enumerate(outside) if sig>>e&1)
                    if m not in inds: continue
                    if any(bool(sig>>e&1)!= (not(m&M[e])) for e in opp): continue
                    mp[sig]=m
                maps[i]=mp
                idx[i]=bin_multisets(w[i],T[i],tuple(mp),r)
                if not idx[i]: break
            if len(idx)!=4 or not all(idx.values()): continue
            # For each exception choose incident regular-vertex counts.
            # Binning by these marginals is just a join of mask multisets.
            rows=[]
            for e in range(r):
                values=[{k[e] for k in idx[i]} if i!=3 else {(M[e]&low).bit_count()} for i in range(5)]
                possibles=[]
                for h in product(*values):
                    de=10-E[e].bit_count()-sum(h)
                    if 0<=de<=budget: possibles.append((h,de))
                rows.append(possibles)
            for pick in product(*rows):
                excdef=sum(v for _,v in pick)
                if excdef>budget: continue
                h=[v for v,_ in pick]
                # Upper bound on *total edges*, independently of degree
                # tests: every pair counted by this maximum is missing.
                maxreg=sum(w[i]*w[(i+1)%5]-max((a[i]*a[(i+1)%5] for a in h),default=0) for i in range(5))
                if maxreg+sum(map(sum,h))+sum(v.bit_count() for v in E)//2<120: continue
                opts={i:idx[i].get(tuple(a[i] for a in h),()) for i in idx}
                if not all(opts.values()): continue
                def gen(i,j,sideexc):
                    for aa,bb in product(opts[i],opts[j]):
                        masks=tuple(chain((maps[i][v] for v in aa),(maps[j][v] for v in bb),(M[e] for e in sideexc)))
                        assert len(masks)==10
                        if 0 not in masks: continue
                        if all(sum(bool(m&v) for m in masks)>=v.bit_count() for v in inds):
                            yield masks
                for a,b in product(gen(0,2,sideA),gen(1,4,sideB)):
                    st["mask_pairs"]+=1
                    G=list(X)+[0]*20
                    def edge(i,j):
                        G[i]|=1<<j; G[j]|=1<<i
                    for j,m in enumerate(a+b,5):
                        for x in range(5):
                            if m>>x&1: edge(x,j)
                    for i,m in enumerate(a,5):
                        for j,n in enumerate(b,15):
                            if not(m&n): edge(i,j)
                    if max(m.bit_count() for m in G)>10 or sum(m.bit_count() for m in G)<240: continue
                    if any(bool(G[i]>>j&1)==bool(G[i]&G[j]) for i,j in combinations(range(25),2)): continue
                    c=classify(G)
                    if c>=0: st["accepted"]+=1
    return st

tm=time.monotonic()
P=profiles()
assert len(P)==39
print("rooted profiles",len(P),"labeled triangle-free X graphs",len(Xgraphs),flush=True)
total=Counter()
for j,(key,z) in enumerate(P):
    total.update(search(key,z))
    print(j+1,"classes",len(representatives),"cumulative",dict(total),"sec",round(time.monotonic()-tm,2),flush=True)
print("independent census by (edges, quotient size):",
      sorted(Counter((m,len(w)) for Q,m,w in representatives).items()))
for Q,m,w in representatives:
    print("class",m,w,tuple(sum(1<<j for j in Q.neighbors(i)) for i in Q))
```
