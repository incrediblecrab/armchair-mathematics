```python
from collections import Counter
from fractions import Fraction as F
from math import isqrt
import networkx as nx

def audit(k):
    T, lam, L = 1000, 520, 2*k-2
    Q = 6*L
    assert L < 148  # A=6 BFS bound cannot exceed the component star here
    u = [0] + [isqrt(T*T//d) for d in range(1,L+4)]
    y = [max(0,u[2]-s-1) for s in u]
    p = {3:13}
    for d in range(4,L+4):
        p[d] = min(2*y[3]*y[d]//T-13,(2*y[4]*y[d]-y[4]**2)//T)
    assert all(T*(p[i]+p[j]) <= 2*y[i]*y[j] for i in p for j in p)
    by_d = [[] for _ in u]
    for c in range(2,L+3):
        for b in (0,1):
            if (c,b)==(2,0): continue
            d = c+b
            B = (c*(u[2]+1-u[d])**2+b*(T-u[d])**2+T-1)//T
            for a in range(c+1):
                W = Q*a//(a+1) if a<3 else Q+6*(a-3)*(c-2)
                v = Q*(B-a*p[d]+(lam//2)*a-lam*b)-lam*W
                by_d[d].append((c-2,v,(c,b,a),B,W))

    states, totals, by_delta = [], Counter(), Counter()
    best_simple = best_pair = None
    samples = []
    for D in range(3,L+4):
        states.extend(by_d[D])
        target = Q*((T-lam)*D+lam*k)
        # Exact loss from the best score per unit of excess. A positive
        # profile must have total loss strictly below 'slack'.
        x0,v0 = 0,0
        for x,v,*_ in states:
            if x and (not x0 or v*x0>v0*x):
                x0,v0 = x,v
        slack = L*v0-x0*target
        if slack<=0: continue
        opts = []
        for x,v,s,B,W in states:
            loss = v0*x-x0*v
            assert loss>=0 and (x or loss>0)
            if loss<slack:
                opts.append((x,loss,s,B,W))
        opts.sort(reverse=True)

        def visit(start,rem,room,profile,amax,dsum):
            nonlocal best_simple,best_pair
            if rem==0 and amax==D and dsum%2==0:
                assert room % x0 == 0
                mixed = F(room,x0*Q*T)
                totals["positive mixed profiles"] += 1
                by_delta[D] += 1
                verts = [s for _,_,s,_,_ in profile]
                deg = [s[2] for s in verts]
                graphical = nx.is_graphical(deg,method="eg")
                sig = sorted(Counter(verts).items())
                if len(samples)<8:
                    samples.append((mixed,sig,graphical))
                if graphical:
                    totals["simple direct degree sequence"] += 1
                    # Pair largest and smallest stub y-values: this minimizes
                    # sum of products even allowing loops and repeated edges.
                    stubs = sorted(y[c+b] for c,b,a in verts for _ in range(a))
                    e = len(stubs)//2
                    pair_penalty = 2*sum(stubs[i]*stubs[-1-i] for i in range(e))
                    Sup = F(sum(row[3] for row in profile),T)-F(pair_penalty,T*T)
                    hnum = Q*(k-e+sum(s[1] for s in verts))+sum(row[4] for row in profile)
                    Hlo = max(D,-((-hnum)//Q))
                    gap = Sup-Hlo
                    best_pair = gap if best_pair is None else max(best_pair,gap)
                    if gap>0: totals["survive endpoint-pair budget"]+=1
                    if best_simple is None or mixed>best_simple[0]:
                        best_simple = (mixed,verts,gap)
            for i in range(start,len(opts)):
                x,loss,s,B,W = opts[i]
                if x<=rem and loss<room:
                    profile.append(opts[i])
                    visit(i,rem-x,room-loss,profile,max(amax,s[0]+s[1]),dsum+s[2])
                    profile.pop()
        visit(0,L,slack,[],0,0)

    print("rank",k,"counts",dict(totals),"all positive by Delta",sorted(by_delta.items()))
    for mixed,sig,graphical in samples:
        print("  mixed upper",mixed,"profile",sig,"graphical",graphical)
    if best_simple is None: return False
    print("largest pair-aware S-H upper among graphical positives:",best_pair)
    mixed,verts,gap = best_simple
    verts = sorted(verts)
    G = nx.havel_hakimi_graph([a for c,b,a in verts])
    assert [G.degree(i) for i in range(len(verts))]==[a for c,b,a in verts]
    pairs = Counter(tuple(sorted((sum(verts[i][:2]),sum(verts[j][:2])))) for i,j in G.edges())
    print("best graphical mixed upper",mixed,"profile",sorted(Counter(verts).items()))
    print("direct complement edges (sorted vertex types, labels from 0):",sorted(nx.complement(G).edges()))
    print("direct endpoint-degree pairs",sorted(pairs.items()),"pair-aware upper",gap)
    for C in nx.connected_components(G):
        print("component size, star, BFS:",len(C),max(0,max(verts[i][2] for i in C)-2),
              F(sum(min(6,max(0,verts[i][2]-5)) for i in C),12))
    if all(c==a for c,b,a in verts) and nx.is_connected(G):
        for i,(c,b,a) in enumerate(verts):
            if b: G.add_edge(i,len(verts)+i)
        assert G.number_of_edges()-len(G)+1==k
        pairs = Counter(tuple(sorted((G.degree(i),G.degree(j)))) for i,j in G.edges())
        print("unit-tail realization: n,m,r,D =",len(G),G.number_of_edges(),nx.radius(G),nx.diameter(G))
        print("exact R = sum count/sqrt(i*j), entries:",sorted(pairs.items()))
    return True

for k in (54,55):
    if audit(k): break
```
