```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
import networkx as nx

seed = (10,73,56,3,97,22,52)
tails, heads = (0,1,3), (2,4,5,6)
M = [r for r in product(tuple(combinations(heads,2)), repeat=3)
     if tuple(sum(v in s for s in r) for v in heads)==(2,1,1,2)]
def bits(r):
    while r:
        b=r&-r
        yield b.bit_length()-1
        r^=b

def acyclic(E):
    p=list(range(14))
    def root(i):
        while p[i]!=i:
            i=p[i]
        return i
    for u,v in E:
        a,b=root(u),root(v)
        if a==b: return False
        p[a]=b
    return True

# Four cuts: arcs leaving X in copy 0/1, arcs entering Y in copy 0/1.
# Initially there are exactly three arcs in each cut. A switch on a
# light arc in copy c loses an exit if the new X-head is in c, and
# loses an entrance if the new Y-tail is in c. No other cut gains.
loss_to_bound=[3-max((z>>(2*i))&3 for i in range(4)) for z in range(256)]
hist=[Counter() for _ in range(3)]
dist=Counter()
chosen=None
triples=list(combinations(range(6),3))
for f,g in product(M,repeat=2):
    D=list(seed)+[r<<7 for r in seed]
    for i,t in enumerate(tails):
        D[t]|=sum(1<<(7+j) for j in f[i])
        D[7+t]|=sum(1<<j for j in g[i])
    X={i for i in range(14) if D[i].bit_count()==3}
    Y=set(range(14))-X
    assert X=={2,4,5,6,9,11,12,13}
    assert Y=={i for i in range(14) if sum((r>>i)&1 for r in D)==3}
    L=[(u,v) for u in sorted(X) for v in bits(D[u]) if v in Y]
    H=[(u,v) for u in sorted(Y) for v in bits(D[u]) if v in X]
    assert len(L)==6 and all(u//7==v//7 for u,v in L)
    assert [(u,v) for u,v in H if u//7==v//7]==[(1,6),(8,13)]
    assert len({u for u,v in L})==len({v for u,v in L})==6
    penalties=[]; legal=[]
    for x,y in L:
        c=x//7
        penalties.append([(int(w//7==c)<<(2*c))+(int(v//7==c)<<(2*(2+c))) for v,w in H])
        legal.append([x!=w and v!=y and not (D[x]>>w&1 or D[v]>>y&1) for v,w in H])
    for omit in combinations(range(len(H)),3):
        forest=acyclic([e for j,e in enumerate(H) if j not in omit])
        for a,b,c in permutations(omit):
            for i,j,k in triples:
                pen=penalties[i][a]+penalties[j][b]+penalties[k][c]
                bound=loss_to_bound[pen]
                assert bound<=2
                hist[0][bound]+=1
                if not (legal[i][a] and legal[j][b] and legal[k][c]): continue
                hist[1][bound]+=1
                if not forest: continue
                hist[2][bound]+=1
                dist[sum(bool((pen>>(2*t))&3) for t in range(4))]+=1
                if chosen is None and bound==2:
                    d=D.copy()
                    for l,h in ((i,a),(j,b),(k,c)):
                        x,y=L[l]; v,w=H[h]
                        d[x]^=(1<<y)|(1<<w)
                        d[v]^=(1<<w)|(1<<y)
                    t=next(t for t in range(4) if (pen>>(2*t))&3)
                    U=sorted(v for v in (Y if t>=2 else X) if v//7==t%2)
                    if t<2:
                        S=sorted({w for v in U for w in bits(d[v])}-set(U))
                    else:
                        S=sorted({v for v in range(14) if any(d[v]>>w&1 for w in U)}-set(U))
                    assert len(S)<=2
                    chosen=(d,'in' if t>=2 else 'out',U,S)
print('splice_minimum_of_four_directed_cut_sizes')
for name,histogram in zip(('all_recipes','simple','simple_and_heavy_forest'),hist):
    print(name,sum(histogram.values()),sorted(histogram.items()))
print('forest_recipes_by_number_of_deficient_cuts',sorted(dist.items()))
print('example_(rows,direction,U,N(U))',chosen,flush=True)

# Independent scope census: do not assume the prior charge inequality
# when generating trees. Count the additional forest orbits it discards.
cat={}
for n in range(1,13):
    for G in (nx.nonisomorphic_trees(n) if n>1 else [nx.empty_graph(1)]):
        col=nx.single_source_shortest_path_length(G,0)
        def canon(z):
            def code(u,p):
                return str((col[u]+z)%2)+'('+''.join(sorted(code(v,u) for v in G[u] if v!=p))+')'
            return min(code(u,None) for u in G)
        k0,k1=canon(0),canon(1)
        p=sum(v%2==0 for v in col.values()); q=n-p
        valid=n-1+sum(d==1 for _,d in G.degree())<=9
        cat[k0]=(k1,p,q,valid)
        cat[k1]=(k0,q,p,valid)
keys=sorted(cat,key=lambda k:(cat[k][1]+cat[k][2],k))
for x,y,h in ((7,7,10),(7,7,11),(6,8,11)):
    ans=Counter()
    def gen(start,p,q,c,path,valid):
        if not c:
            if p==q==0 and (x!=y or sorted(path)<=sorted(cat[k][0] for k in path)):
                ans[valid]+=1
            return
        for i in range(start,len(keys)):
            k=keys[i]
            _,a,b,ok=cat[k]
            if (a+b)*c>p+q: break
            if a<=p and b<=q:
                gen(i,p-a,q-b,c-1,path+(k,),valid and ok)
    gen(0,y,x,14-h,(),True)
    print('forest_orbit_census',x,y,h,'unrestricted',sum(ans.values()),
          'charge_admissible',ans[True],'extra_unrestricted',ans[False],flush=True)
```
