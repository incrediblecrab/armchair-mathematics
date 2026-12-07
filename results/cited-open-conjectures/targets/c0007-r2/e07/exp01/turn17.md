```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
from time import monotonic
import networkx as nx

def f(n):
    return comb(n-4,2) if n>=6 else 0

# Independent outer cover, now retaining the actual number of common
# RED neighbours already present in H. Record the stages rather than
# identifying an unexplained fifth profile with one of the four.
P=list(combinations(range(6),2))
V=range(6)
profiles={e:[] for e in (210,212,213,214)}
for target in profiles:
    hist=Counter()
    for G in nx.graph_atlas_g():
        if len(G)!=6:continue
        E=set(tuple(sorted(q)) for q in G.edges())
        z=len(E)
        if z>126+95-target:continue
        subs=[(S,sum(q in E for q in combinations(S,2))) for k in range(7) for S in combinations(V,k)]
        if any(len(S)==5 and t in (0,10) for S,t in subs):continue
        cs=[]
        for S,t in subs:
            if 2<=len(S)<=4 and t==comb(len(S),2):
                common=sum(all(G.has_edge(v,a) for a in S) for v in V if v not in S)
                cs.append((S,18-{2:12,3:5,4:0}[len(S)],common))
        aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        for w in range(91,96):
            h=126+w-z-target
            if h<0:continue
            for add in combinations_with_replacement(V,h):
                x=tuple(G.degree(i)+add.count(i) for i in V)
                if any(tuple(x[p[i]] for i in V)<x for p in aut):continue
                hist["degree and ordinary monochromatic cliques"]+=1
                if any(sum(x[i] for i in S)<lb for S,lb,_ in cs):continue
                hist["clique common-side caps"]+=1
                if any(w+t+len(S)*18-sum(x[i] for i in S)<max(f(18+len(S)),f(19+len(S))-18)
                       for S,t in subs):continue
                hist["subset densities"]+=1
                if any(sum(x[i] for i in S)<lb+c for S,lb,c in cs):continue
                hist["subtract common H vertices"]+=1
                profiles[target].append((w,sum(1<<j for j,q in enumerate(P) if q in E),x))
    print("degree-18 weighted profiles",target,dict(hist),flush=True)

# For 212 enumerate all incidence multisets of the eighteen W vertices
# into H. Structurally interchangeable rows split by the next H-column;
# the row labels have nothing to do with their positions in the order.
def rows(hm,x):
    E=[q for j,q in enumerate(P) if hm>>j&1]
    adj=[sum(1<<b for b in V if tuple(sorted((a,b))) in E) for a in V]
    cs=[]
    for k,cap in ((2,12),(3,5),(4,0)):
        for S in combinations(V,k):
            if not all(q in E for q in combinations(S,2)):continue
            sm=sum(1<<v for v in S)
            c=sum(all(adj[v]>>u&1 for u in S) for v in V if v not in S)
            cs.append((sm,cap-c))
    order=sorted(V,key=lambda a:(-sum(a in q and sum(x[v] for v in q)==6 for q in E),-adj[a].bit_count(),a))
    def rec(j,L,used):
        if j==6:
            yield tuple(sorted(m for m,n in L for _ in range(n)))
            return
        a=order[j];bit=1<<a;T=used|bit
        need=[(m,c) for m,c in cs if m&T==m and m&bit]
        # Bounding the total available capacity avoids iterating over
        # labelled allocations of otherwise identical W vertices.
        def split(i,k,B):
            if i==len(L):
                if k or any(sum(n for u,n in B if not u&m)>c for m,c in need):return
                yield from rec(j+1,B,T)
                return
            m,n=L[i]
            for v in range(max(0,k-sum(z for _,z in L[i+1:])),min(k,n)+1):
                yield from split(i+1,k-v,B+([(m,n-v)] if n>v else [])+([(m|bit,v)] if v else []))
        yield from split(0,x[a],[])
    yield from rec(0,[(0,18)],0)

# If U is the W part of a red H edge's common neighbourhood, it is
# triangle-free. Keep the largest U deterministically. The rest F
# has order g. Enumerate ALL RED GRAPHS ON F (up to seven vertices)
# up to isomorphism, and their degrees into U via exact integer
# profiles. Further constraints on the order can only remove cases.
atlas=nx.graph_atlas_g()
from functools import lru_cache
@lru_cache(None)
def cores(w,s):
    g=18-s
    if g>7:return None
    maxu={11:26,12:29}.get(s,5*s//2)
    Q=list(combinations(range(g),2))
    res=[]
    for G in atlas:
        if len(G)!=g:continue
        E=set(tuple(sorted(q)) for q in G.edges())
        if any(all(q in E for q in combinations(S,2)) for S in combinations(range(g),4)):continue
        if any(not any(q in E for q in combinations(S,2)) for S in combinations(range(g),6)):continue
        z=len(E)
        d=[G.degree(i) for i in range(g)]
        lo=[max(0,s+d[i]-12) for i in range(g)] # misses into U
        cs=[]
        for k,cap in ((2,5),(3,0)):
            for S in combinations(range(g),k):
                if all(q in E for q in combinations(S,2)):
                    common=sum(all(G.has_edge(i,v) for i in S) for v in range(g) if v not in S)
                    cs.append((S,s-cap+common))
        for u in range(f(s),maxu+1):
            sum_miss=g*s+u+z-w
            slack=sum_miss-sum(lo)
            if slack<0:continue
            for q in combinations_with_replacement(range(g),slack):
                t=tuple(lo[i]+q.count(i) for i in range(g))
                if max(t)>s or any(sum(t[v] for v in S)<lb for S,lb in cs):continue
                # Every U+i and U+i+j is also subject to the density floor.
                if any(u+s-t[i]<f(s+1) for i in range(g)):continue
                if any(u+2*s-t[i]-t[j]+int((i,j) in E)<f(s+2) for i,j in Q):continue
                res.append((z,u))
    return sorted(set(res))

for target in (213,212):
    st=monotonic()
    cnt=Counter(); byprof=Counter(); openex={}
    for w,hm,x in profiles[target]:
        E=[q for j,q in enumerate(P) if hm>>j&1]
        pairs=[(a,b,(1<<a)|(1<<b)) for a,b in E]
        for M in rows(hm,x):
            cnt["row tables"]+=1
            s,a,b,Q=max((sum(not(m&q) for m in M),a,b,q) for a,b,q in pairs)
            F=[m for m in M if m&Q];g=len(F)
            C=cores(w,s)
            if C is None:
                cnt["no 11- or 12-side"]+=1
                byprof[w,hm,x,s]+=1
                continue
            # T=F+H+p has seven more vertices than F; density is
            # checked on T and on F plus every H subset with/without p.
            bound=0
            for k in range(7):
                for S in combinations(V,k):
                    sm=sum(1<<i for i in S)
                    ez=sum(q in E for q in combinations(S,2))
                    cross=sum(k-(sm&m).bit_count() for m in F)
                    bound=max(bound,max(f(g+k),f(g+k+1)-g)-ez-cross)
            good=[(z,u) for z,u in C if z>=bound]
            if not good:
                cnt["eliminated by F density"]+=1
                continue
            cnt["surviving row tables"]+=1
            byprof[w,hm,x,s]+=1
            openex.setdefault((w,hm,x,s),(Counter(M),C,bound))
        if monotonic()-st>100:
            print("time cutoff after profile",w,hex(hm),x,flush=True)
            break
    print("profile-and-row projection",target,dict(cnt),"survivors by profile/side size",
          sorted(byprof.items()),"sample",next(iter(openex.items()),None),flush=True)
```
