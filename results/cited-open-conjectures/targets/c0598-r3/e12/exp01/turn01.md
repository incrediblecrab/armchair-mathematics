```python
from itertools import combinations
from collections import Counter
import json
import networkx as nx

def has_p6(g):
    def extend(v, available, n):
        if n == 6:
            return True
        choices = g[v] & available
        rest = available & ~g[v]
        while choices:
            bit = choices & -choices
            choices ^= bit
            if extend(bit.bit_length()-1, rest, n+1):
                return True
        return False
    allv = (1 << len(g))-1
    return any(extend(v, allv ^ (1 << v), 1) for v in range(len(g)))

def edge(g, u, v):
    g[u] |= 1 << v
    g[v] |= 1 << u

def cycle(t):
    g = [0]*t
    for i in range(t):
        edge(g, i, (i+1) % t)
    return g

assert not has_p6(cycle(6)) and has_p6(cycle(7))
cells = [(a,b) for a in range(2,7) for b in range(a,7)
         if 5 <= a+b <= 9 and (a,b) != (4,4) and 8*(a+b)-2*a*b >= 24]
atlas = nx.graph_atlas_g()
for a,b in cells:
    def types(s,other):
        return [f.number_of_edges() for f in atlas if len(f)==s
                and max(dict(f.degree()).values())+other+1<=7]
    left,right=types(a,b),types(b,a)
    budget=8*(a+b)-2*a*b-24
    profiles=sum(2*(i+j)<=budget for i in left for j in right)
    print("shores", (a,b), "budget", budget, "ordered shore-graph profiles", profiles)

# H is missed by adjacent guards a,b. Their distinct private representatives
# x,y are outside H. Enumerate H-neighborhoods of x,y and the edge xy.
# Then extend by one more anchor z: it sees the opposite guard, may see its
# own guard, and must miss both private representatives.
catalog = {}
for t in (4,5,6):
    a,b,x,y = range(t,t+4)
    nmask=1<<t
    transforms=[]
    for sign in (1,-1):
        for offset in range(t):
            transforms.append([sum(1<<((offset+sign*i)%t) for i in range(t) if m>>i&1)
                               for m in range(nmask)])
    records=[]
    basecount=Counter()
    domains=Counter()
    for X in range(nmask):
        for Y in range(nmask):
            if any((p[X],p[Y]) < (X,Y) for p in transforms):
                continue
            for xy in (0,1):
                g=cycle(t)+[0]*4
                edge(g,a,b); edge(g,a,x); edge(g,b,y)
                if xy:
                    edge(g,x,y)
                for i in range(t):
                    if X>>i&1: edge(g,x,i)
                    if Y>>i&1: edge(g,y,i)
                if max(m.bit_count() for m in g)>7 or has_p6(g):
                    continue
                basecount[xy]+=1
                row=[]
                for own,opposite in ((a,b),(b,a)):
                    per=[]
                    for link in (0,1):
                        ok=[]
                        for Z in range(nmask):
                            gz=g.copy()+[0]
                            edge(gz,t+4,opposite)
                            if link: edge(gz,t+4,own)
                            for i in range(t):
                                if Z>>i&1: edge(gz,t+4,i)
                            if not has_p6(gz):
                                ok.append(Z)
                        per.append(ok)
                    row.append(per)
                domains[tuple(len(d)-1 for side in row for d in side)]+=1
                records.append([X,Y,xy,row])
    catalog[t]=records
    print("C"+str(t), "private-pair dihedral types by xy:", sorted(basecount.items()),
          "distinct four-domain size profiles:",len(domains),
          "types allowing a nonempty anchor row:",
          sum(any(any(m for m in d) for side in r[3] for d in side) for r in records))
with open("rectangle_local_catalog.json","w") as f:
    json.dump(catalog,f,separators=(",",":"))
```
