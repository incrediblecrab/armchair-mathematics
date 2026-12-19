```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
import networkx as nx

# Independent order-14 leaf certificate. Generate only trees that could
# satisfy the component budget 10. Identify the two copies of z only after
# pairing components; do not choose either endpoint of the A->B matching.
def treecode(g, centers, colors):
    def go(x, p):
        return colors[x], tuple(sorted(go(y,x) for y in g[x] if y != p))
    return min(go(x,-1) for x in centers)

lib = defaultdict(set)
for j in range(5,11):
    for g in nx.nonisomorphic_trees(j):
        centers = nx.center(g)
        color = nx.bipartite.color(g)
        leaves = {i for i in g if len(g[i]) == 1}
        for flip in (0,1):
            R = {i for i in g if color[i] == flip}
            C = set(g)-R
            if len(R)>8 or len(C)>7:
                continue
            for ex in [-1]+sorted(C):
                if j+(ex>=0)+len(leaves-{ex})>10:
                    continue
                if any(len(g[i])>4+(i==ex) for i in g):
                    continue
                for zr,zc in product([-1]+sorted(R),[-1]+sorted(C)):
                    if zr>=0 and zc in g[zr]:
                        continue
                    labs = {i:(int(i in C),int(i in (zr,zc)),int(i==ex)) for i in g}
                    sig = (len(R),len(C),int(zr>=0),int(zc>=0),int(ex>=0))
                    lib[sig].add(treecode(g,centers,labs))

def pairs():
    want = (8,7,1,1,1)
    for s,trees in list(lib.items()):
        r = tuple(a-b for a,b in zip(want,s))
        if r not in lib or r<s:
            continue
        for g,h in product(trees,lib[r]):
            if s!=r or g<=h:
                yield g,h

A, B, Z = 63, 8128, 13
ALL = (1<<14)-1
assert B==sum(1<<i for i in range(6,13))

def unpack(f):
    off = [6,0]
    groups = []
    N = [[0]*14 for _ in range(2)]
    D = [[3]*14 for _ in range(2)]
    for tree in f:
        group = []
        def read(tree,p):
            (side,z,ex),kids = tree
            x = Z if z else off[side]
            if not z:
                off[side] += 1
            D[side][x] = 4+ex
            group.append((side,x))
            if p is not None:
                N[side][x] |= 1<<p
                N[1-side][p] |= 1<<x
            for kid in kids:
                read(kid,x)
        read(tree,None)
        groups.append(group)
    assert off==[13,6]
    assert sum(map(int.bit_count,N[0]))==13
    return groups,N,D

@cache
def shorechoices(x,y,u):
    # Enumerate U,S themselves. When z lies in S, this is a one-deletion
    # cut in H; otherwise it is a two-deletion cut in H with z reattached.
    res = []
    rest = set(range(14))-{x,y}
    for others in combinations(sorted(rest),u-1):
        U = (1<<x)+sum(1<<i for i in others)
        for i,j in combinations(sorted(rest-set(others)),2):
            K = U|(1<<i)|(1<<j)
            res.append((K,U,others))
    return res

def test(groups,N,D):
    # Stages: only non-crossing light slots at root and fixed old/incident
    # heavy neighbors at other shore vertices; then full local degree slots;
    # then no mixed cut. No disjointness among the chosen cuts is demanded
    # in this enumeration beyond the necessary numerical component budget.
    outcomes = [True]*3
    indiv = [True]*3
    minbad = [0]*3
    for group in groups:
        leaf = [(s,x) for s,x in group if N[s][x].bit_count()==1]
        base = sum(D[s][x]-3 for s,x in group)+sum(D[s][x]==4 for s,x in leaf)
        slack = 10-base
        assert 0<=slack<=1
        cost = [0]*3
        for s,x in leaf:
            y = N[s][x].bit_length()-1
            low,light = ((A,B),(B,A))[s]
            bit = 1<<x
            mins = [slack+1]*3
            # All leaves have initial own-shore size three: a degree-four
            # leaf cannot use size two, and a degree-five leaf needs three.
            for d in range(slack+1):
                for K,U,others in shorechoices(x,y,3+d):
                    if (K&light&~bit).bit_count()<D[s][x]-1:
                        continue
                    if any(N[s][i]&~K for i in others):
                        continue
                    mins[0] = min(mins[0],d)
                    for i in others:
                        avail = K & ~(1<<i)
                        h = N[s][i]
                        if low>>i&1:
                            slots=(avail&~light).bit_count()+min(1,(avail&light).bit_count())
                        else:
                            slots=h.bit_count()+(avail&light).bit_count()
                        if slots<D[s][i]:
                            break
                    else:
                        mins[1] = min(mins[1],d)
                        if not ((U&low) and ((ALL^K)&light)):
                            mins[2] = min(mins[2],d)
                            break
                if mins[2]<=d:
                    break
            for k,m in enumerate(mins):
                cost[k]+=m
                if m>slack:
                    indiv[k]=False
                    minbad[k]+=1
        for k,m in enumerate(cost):
            outcomes[k] &= m<=slack
    return indiv,outcomes,minbad

tot=Counter()
stages=[Counter() for _ in range(3)]
hist=defaultdict(Counter)
for f in pairs():
    groups,N,D=unpack(f)
    ex='z' if D[1][13]==5 else 'A'
    ind,joint,bad=test(groups,N,D)
    tot[ex]+=1
    for k in range(3):
        stages[k][ex,'individual']+=ind[k]
        stages[k][ex,'sum']+=joint[k]
        hist[ex,k][bad[k]]+=1

print("initial forests",dict(tot))
for k,tag in enumerate(("fixed-neighbor and root slots","all local degree slots","plus mixed-cut rule")):
    print(tag,dict(stages[k]))
    for ex in ('A','z'):
        print(ex,"number of individually impossible leaves : forest count",sorted(hist[ex,k].items()))
```
