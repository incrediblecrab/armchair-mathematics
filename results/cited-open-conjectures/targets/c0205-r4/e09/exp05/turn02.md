```python
from itertools import combinations
from collections import Counter
import networkx as nx

P, Q = set(range(8)), set(range(8,16))
V = P | Q
H = {(8+i,j) for i in (0,3) for j in (i,i+1,i+2)}
H |= {(8+j,i) for i in (0,3) for j in (i+1,i+2)}
H.add((14,6))
e = (13,3)  # q5 -> p3
plants = [((9,0),{9,12,13},{3,15}),
          ((11,4),V-{4,1,2,8,7},{8,7})]
U = {(i,j) for i in V for j in V
     if i!=j and (i in P or j in Q or (i,j) in H)}
for f,X,S in plants:
    U -= {(i,j) for i in X for j in V-X-S if (i,j)!=f}

# Each planted Q row has exactly four possible heads; dually each
# planted P column has exactly four possible tails.
M = H | {(i,j) for i,j in U if i in {9,12,13} or j in {1,2,4}}
assert H <= U and len(M-H)==18
out = [3+(i in Q)-sum(u==i for u,v in M) for i in range(16)]
ind = [3+(j in P)-sum(v==j for u,v in M) for j in range(16)]
assert min(out+ind)>=0 and sum(out)==sum(ind)==27
O = {(i,j) for i,j in U-M if out[i] and ind[j]}
def mask(xs):
    return sum(1<<i for i in xs)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def union_table(E):
    rows = [mask(j for u,j in E if u==i) for i in range(16)]
    tab = [0]*65536
    for m in range(1,65536):
        b=m&-m
        tab[m]=tab[m-b] | rows[b.bit_length()-1]
    return tab
hreach, mreach = union_table(H-{e}), union_table(M-{e})
rows=[mask(j for u,j in O if u==i) for i in range(16)]
cols=[mask(i for i,v in O if v==j) for j in range(16)]
def rowcap(i,m):
    return ((m&255).bit_count()+bool(m>>8)) if i in P else m.bit_count()
def colcap(j,m):
    return ((m>>8).bit_count()+bool(m&255)) if j in Q else m.bit_count()
assert all(rowcap(i,rows[i])>=out[i] and colcap(i,cols[i])>=ind[i] for i in V)

def completion_flow(X,Y):
    g=nx.DiGraph()
    for i in V:
        g.add_edge('s',i,capacity=out[i])
        g.add_edge(16+i,'t',capacity=ind[i])
    for i in P:
        g.add_edge(i,32+i,capacity=1)
    for j in Q:
        g.add_edge(48+j,16+j,capacity=1)
    for i,j in O:
        if X>>i&1 and Y>>j&1:
            continue
        if i in P and j in Q:
            g.add_edge(32+i,48+j,capacity=1)
        else:
            g.add_edge(i,16+j,capacity=1)
    return nx.maximum_flow_value(g,'s','t')
assert completion_flow(0,0)==27

counts=[0]*6
seps=Counter()
flows=Counter()
bysep=Counter()
for pair in combinations(sorted(V-set(e)),2):
    S=mask(pair)
    free=65535^S^mask(e)
    t=free
    while True:
        X=t | (1<<e[0])
        Y=65535^X^S
        counts[0]+=1
        if not hreach[X]&Y:
            counts[1]+=1
            if not mreach[X]&Y:
                counts[2]+=1
                seps[pair]+=1
                if all(rowcap(i,rows[i]&~Y)>=out[i] for i in bits(X)):
                    counts[3]+=1
                    if all(colcap(j,cols[j]&~X)>=ind[j] for j in bits(Y)):
                        counts[4]+=1
                        val=completion_flow(X,Y)
                        flows[val]+=1
                        bysep[pair]+=1
                        counts[5]+=val==27
        if not t:
            break
        t=(t-1)&free
print('q5->p3 cut counts [all, mandatory heavy, all mandatory, row bounds, row+column bounds, integral completion]:',counts)
print('Separators surviving mandatory arcs:',sorted(seps.items()))
print('Separators reaching flow test:',sorted(bysep.items()))
print('Residual flow histogram (27 required):',sorted(flows.items()))
```
