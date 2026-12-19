```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import factorial, prod
import networkx as nx

C = 511
pc = int.bit_count
bit = lambda i: 1 << i
classes = (tuple(range(9,12)), tuple(range(12,15)), tuple(range(15,19)))
cm = tuple(sum(map(bit, g)) for g in classes)
pairs = list(combinations(range(9), 2))
five = [(sum(map(bit, t)), t) for t in combinations(range(9), 5)]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def venn(a,b,c):
    def key(a,b):
        return (pc(a),pc(b),pc(c),pc(a&b),pc(a&c),pc(b&c),pc(a&b&c))
    return min(key(a,b),key(b,a))

# Each key determines all eight Venn-region counts. Keep all its placements
# here; quotient them by the automorphisms of the unmarked cover graph below.
masks = [m for m in range(512) if pc(m) <= 3]
pools = defaultdict(list)
for c in masks:
    compat = [m for m in masks if m != c and pc(m|c) <= 4]
    for a,b in combinations(compat,2):
        cap = 2 + 3*(pc(a)+pc(b)) + 4*pc(c)
        if cap >= 25 and pc(a|b) <= 4:
            pools[venn(a,b,c)].append((a,b,c))
print("Venn types / placements (smaller classes unordered):",
      len(pools),sum(map(len,pools.values())),flush=True)

# Reverse the two enumeration loops: plant once on fixed cover labels,
# quotient the completions, then place each Venn type in every position.
plant = [(i,j) for i,j in pairs if i<5 and j<8]
assert len(plant)==25
opt = [p for p in pairs if p not in plant]
assert len(opt)==11
covertypes = defaultdict(list)
for mask in range(2048):
    e = 25 + pc(mask)
    if e>32: continue
    E = plant + [opt[j] for j in bits(mask)]
    # The five planted centers differ only by their adjacency to vertex 8.
    nbr8 = {i for i in range(5) if (i,8) in E}
    if nbr8 != set(range(len(nbr8))): continue
    H = nx.Graph()
    H.add_nodes_from(range(9))
    H.add_edges_from(E)
    deg = tuple(sorted(d for v,d in H.degree()))
    if any(nx.is_isomorphic(H,J) for J in covertypes[deg]): continue
    covertypes[deg].append(H)
covers = sorted((H for group in covertypes.values() for H in group),
                key=lambda H:H.number_of_edges())
print("Unmarked cover graphs by edge count:",
      sorted(Counter(H.number_of_edges() for H in covers).items()),flush=True)

def actions(R):
    cells = []
    for i in range(9):
        for cell in cells:
            j=cell[0]
            if not ((R[i]^R[j]) & ~(bit(i)|bit(j))):
                cell.append(i)
                break
        else: cells.append([i])
    Q=nx.Graph()
    perms=[]
    for j,g in enumerate(cells):
        Q.add_node(j, color=(len(g), bool(len(g)>1 and R[g[0]] & bit(g[1]))))
        for x,y in zip(g,g[1:]):
            p=list(range(9)); p[x],p[y]=p[y],p[x]; perms.append(p)
    for i,j in combinations(range(len(cells)),2):
        if R[cells[i][0]] & bit(cells[j][0]): Q.add_edge(i,j)
    maps=nx.algorithms.isomorphism.GraphMatcher(Q,Q,node_match=lambda a,b:a==b)
    qaut=0
    for f in maps.isomorphisms_iter():
        qaut+=1
        if all(j==f[j] for j in f): continue
        p=list(range(9))
        for j,g in enumerate(cells):
            for x,y in zip(g,cells[f[j]]): p[x]=y
        perms.append(p)
    return [[sum(bit(p[i]) for i in bits(m)) for m in range(512)] for p in perms], \
           qaut*prod(factorial(len(g)) for g in cells)

@lru_cache(None)
def centers(R):
    cl=[]; usable=[]
    for s,t in five:
        if all((R[i]|bit(i)) & s == s for i in t):
            cl.append(s)
            i,j,k,l,m=t
            d=R[i]&R[j]&R[k]&R[l]&R[m]
            # With only two cover vertices the path has <=3 independent
            # runs, totaling <=4 independent vertices even after an I-I add.
            if pc(d)>=3: usable.append((s|d,i,j,k,l,m))
    return cl,usable

def path7(G,T):
    # Of several degree-one vertices with the same neighbor, a P7 can
    # use at most one. Isolates cannot occur on a P7.
    left=T; leafnbr=0
    for i in bits(T):
        n=G[i]&T
        if not n: left ^= bit(i)
        elif not (n & (n-1)):
            if leafnbr & n: left ^= bit(i)
            leafnbr |= n
    if pc(left)<7: return False
    def extend(i,avail,k):
        moves=avail&G[i]
        if k==1: return bool(moves)
        while moves:
            b=moves & -moves
            if extend(b.bit_length()-1,avail^b,k-1): return True
            moves ^= b
        return False
    return any(extend(i,left^bit(i),6) for i in bits(left))

def contains(G,cs,need=0):
    needC=need&C
    for sd,i,j,k,l,m in cs:
        if needC & ~sd: continue
        T=G[i]&G[j]&G[k]&G[l]&G[m]
        if pc(T)>=7 and not ((need & ~C) & ~T) and path7(G,T):
            return True
    return False

def runhost(R,O,cs):
    G=list(R)+[0]*10
    for o,vs,im in zip(O,classes,cm):
        n=C^o
        for i in bits(n): G[i] |= im
        for v in vs: G[v]=n
    if contains(G,cs): return 0
    def repairs(i,j):
        G[i] ^= bit(j); G[j] ^= bit(i)
        use=centers(tuple(r&C for r in G[:9]))[1] if j<9 else cs
        ok=contains(G,use,bit(i)|bit(j))
        G[i] ^= bit(j); G[j] ^= bit(i)
        return ok
    if not all(repairs(i,vs[0]) for o,vs in zip(O,classes) for i in bits(o)):
        return 1
    if not all(repairs(i,j) for i,j in pairs if not R[i]&bit(j)):
        return 2
    if not all(repairs(classes[h][0], classes[k][int(h==k)])
               for h in range(3) for k in range(h,3)):
        return 3
    return 4

# Stage columns are cumulative: CI common-K5 filter; target-free;
# all CI repairs; additionally all CC repairs; additionally all II repairs.
tot=defaultdict(lambda:[0]*5)
lab=defaultdict(lambda:[0]*5)
hits=0
for ix,H in enumerate(covers):
    R=tuple(sum(bit(j) for j in H[i]) for i in range(9))
    e=H.number_of_edges()
    cl,cs=centers(R)
    ok=[False]*512
    for o in masks:
        ok[o]=all(any(not (s & ~(R[i] & ~o)) for s in cl) for i in bits(o))
    whole=sum(bit(i) for i in range(9) if pc(R[i])==8)
    perms,aut=actions(R)
    seen=set()
    for vk,placements in pools.items():
        if e > 2+3*(vk[0]+vk[1])+4*vk[2]: continue
        for O in placements:
            a,b,c=O
            if not (ok[a] and ok[b] and ok[c]) or O in seen: continue
            orbit=[O]; seen.add(O)
            for x,y,z in orbit:
                for p in perms:
                    u,v=p[x],p[y]
                    nxt=(min(u,v),max(u,v),p[z])
                    if nxt not in seen:
                        seen.add(nxt); orbit.append(nxt)
            stage=runhost(R,O,cs)
            univ=bool(whole & ~(a|b|c))
            weight=2*len(orbit)*(factorial(9)//aut)
            for j in range(stage+1):
                tot[univ][j]+=1; lab[univ][j]+=weight
            if stage==4:
                hits+=1
                if hits<=8:
                    print("HIT: cover edges, omitted-neighbor masks, edge count:",
                          sorted(H.edges()),O,e+90-3*(pc(a)+pc(b))-4*pc(c),flush=True)
    if ix+1==len(covers) or covers[ix+1].number_of_edges()!=e:
        print("through cover edge count",e,"cumulative orbit counts",
              {k:v[:] for k,v in tot.items()},flush=True)
print("FINAL orbit counts (key = has universal vertex):",dict(tot))
print("FINAL labeled counts (C and the three vertex classes fixed):",dict(lab))
```
