```python
from collections import Counter
from itertools import permutations
from math import comb, gcd
import networkx as nx

# A is the triangle with rim (1,0),(0,1),(-1,-1); B is the diamond
# with rim (1,0),(0,1),(-1,0),(0,-1), in complementary Z^2 planes.
# Q=conv(A union B), P=Q x Delta_(l-1), in the full product lattice.
# g rotates both rims one step, fixing every simplex coordinate.
# Each P has a unit-square face (a rim edge times a simplex edge)
# for which invariant heights cannot choose a diagonal.
#
# The 12 base simplices are 0 * (one A edge) * (one B edge).
# Order their vertices in blocks O,A,B, with each edge in rim order.
# These orders agree on overlaps. Take all monotone path simplices
# in each base simplex times Delta: a unimodular invariant triangulation.
# Test all six block orders. Only the zero box occurs.

def rot(v,e):
    if v == 0: return 0
    if v <= 3: return 1+(v-1+e)%3
    return 4+(v-4+e)%4

def rim_words(q,offset,n):
    # Unique positive barycentric coordinates on the minimal rim cone.
    yield 0, ()
    for z in range(n-1):
        for i in range(q):
            v=offset+i
            yield z+1, (v,)*(z+1)
            for u in range(1,z+1):
                yield z+1, (v,)*u+(offset+(i+1)%q,)*(z+1-u)

def experiment(l):
    def shell(q,j,e):
        return 1 if j==0 else (q*j if e%q==0 else 0)
    def I(n,e):
        return comb(n-1,l-1)*sum(shell(3,i,e)*shell(4,j,e)
                                 for i in range(n) for j in range(n-i))
    def trV(e):
        return l+(2 if e%3==0 else -1)+(2,0,-2,0)[e%4]
    traces=[I(l+1,e)-trV(e)*I(l,e) for e in range(12)]
    orders=(1,2,3,4,6,12)
    byorder=tuple(traces[next(e for e in range(12) if 12//gcd(e,12)==o)] for o in orders)
    print("l",l,"dimension",l+3,"codegree",l,"facets",12*comb(l+3,4),
          "interior counts", (I(l,0),I(l+1,0)), "h3 by order",byorder,
          "trivial",sum(traces)//12)
    group=[[8*j+rot(v,e) for j in range(l) for v in range(8)] for e in range(12)]
    def move(f,e): return tuple(sorted(group[e][v] for v in f))
    def rep(f): return min(move(f,e) for e in range(12))
    records={}
    for n in (l,l+1):
        arr=[]
        for a,A in rim_words(3,1,n):
            for b,B in rim_words(4,4,n):
                if a+b<n: arr.append(((0,)*(n-a-b),A,B))
        assert len(arr)*comb(n-1,l-1)==I(n,0)
        records[n]=arr
    summaries={}
    for order in permutations(range(3)):
        def faces(n):
            out=set()
            for words in records[n]:
                word=sum((words[i] for i in order),())
                for double in (range(l) if n==l+1 else [-1]):
                    layers=[j for j in range(l) for _ in range(1+(j==double))]
                    f=tuple(sorted({8*j+v for j,v in zip(layers,word)}))
                    if len(f)==n: out.add(f)
            return out
        mins,co=faces(l),faces(l+1)
        assert len(mins)==I(l,0) and len(co)-4*len(mins)==traces[0]
        mr={x:rep(x) for x in mins}
        cr={rep(y) for y in co}
        G=nx.MultiGraph()
        G.add_nodes_from(set(mr.values())|cr)
        for y in cr:
            stab=[e for e in range(12) if move(y,e)==y]
            flags=set()
            for i in range(len(y)):
                x=y[:i]+y[i+1:]
                if x in mins: flags.add(min(move(x,e) for e in stab))
            for x in flags: G.add_edge(mr[x],y)
        cost={}
        for x in set(mr.values()):
            stab=[e for e in range(12) if move(x,e)==x]
            num=sum(trV(e)-sum(group[e][v]==v for v in x) for e in stab)
            assert num%len(stab)==0
            cost[x]=num//len(stab)
            assert 0<=cost[x]<=G.degree(x)-1
        sig=Counter()
        for nodes in nx.connected_components(G):
            left=nodes&cost.keys()
            right=len(nodes)-len(left)
            beta=G.subgraph(nodes).number_of_edges()-len(nodes)+1
            contribution=right-sum(cost[x] for x in left)
            sig[(len(left),right,beta,contribution)]+=1
        assert sum(r[3]*count for r,count in sig.items())*12==sum(traces)
        summaries.setdefault(tuple(sorted(sig.items())),[]).append(''.join('OAB'[i] for i in order))
    for sig,names in summaries.items():
        print(" ",','.join(names),"components ((left,right,cycle rank,invariants),count):",sig)

for l in (2,3,4,5,6):
    experiment(l)
```
