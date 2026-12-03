```python
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from tempfile import NamedTemporaryFile
import pickle
import networkx as nx

# P = outdegree 4, Q = indegree 4, r = number in neither class.
# h >= max(p,q)+5*r+max(0,4-r); a heavy forest has 16+r vertices.
# Each component has order <=9: for a nontrivial tree m+leaves <=11.
profiles = [(p, 16-r-p, r) for r in range(17) for p in range(17-r)
            if max(p, 16-r-p)+5*r+max(0,4-r) <= 16+r-2]
print("profiles before planting:", profiles, flush=True)
assert all(r == 0 for p,q,r in profiles)

def image(mask, g):
    return sum(1 << g[i] for i in range(len(g)) if mask >> i & 1)

def pack(H, g, planted):
    # x=|X|-1, y=|Y|-1; x+y=11. At a heavy head sum(x)<=15-indeg;
    # at a heavy tail sum(y)<=15-outdeg, by shared-end disjointness.
    h = len(H)
    mate = [H.index((g[u],g[v])) for u,v in H]
    rows = [[j for j,(s,t) in enumerate(H) if s == u] for u,v in H]
    cols = [[j for j,(s,t) in enumerate(H) if t == v] for u,v in H]
    fixed_inc = {z for u,v in H if u == g[u] and v == g[v] for z in (u,v)}
    # An arc between fixed vertices must be heavy: otherwise the fixed
    # low semidegree would be odd. Without such an arc, a fixed high
    # semidegree is even and hence at least 6.
    cap = [9 if i == g[i] and i not in fixed_inc else 10 for i in range(len(g))]
    x = [2 if len(row)==1 else 1 for row in rows]
    y = [2 if len(col)==1 else 1 for col in cols]
    for j,(u,v) in enumerate(H):
        if j in planted:
            # At the head use X=A (delete the other planted head);
            # at the tail use Y=B (delete the other planted tail).
            x[j], y[j] = 7, 5
        elif u == g[u] and v != g[v]:
            x[j] = max(x[j],5)  # Y disjoint from its mirror, hence |Y|<=7
        elif v == g[v] and u != g[u]:
            y[j] = max(y[j],5)
    while True:
        old = (tuple(x),tuple(y))
        for j,(u,v) in enumerate(H):
            sx, sy = sum(x[t] for t in cols[j]), sum(y[t] for t in rows[j])
            if sx > cap[v] or sy > cap[u]:
                return False
            if j not in planted:
                x[j] = max(x[j],x[mate[j]],11-cap[u]+sy-y[j])
                y[j] = max(y[j],y[mate[j]],11-cap[v]+sx-old[0][j]
                           if x[j] == old[0][j] else
                           11-cap[v]+sum(x[t] for t in cols[j] if t != j))
                if x[j]+y[j] > 11:
                    return False
        if old == (tuple(x),tuple(y)):
            return True

# A block is one invariant heavy-tree component or two exchanged copies.
# Decorate whole vertex pairs as A/B. The two fixed points are unlabelled.
blocks = defaultdict(list)
stats = Counter()

def decorate(P,H,g,autos,double):
    n = len(g)
    pairs = [(i,j) for i,j in enumerate(g) if i<j]
    f = n-2*len(pairs)
    F = sum(1<<i for i in range(n) if i==g[i])
    for bits in range(1<<len(pairs)):
        A = sum((1<<i)|(1<<j) for k,(i,j) in enumerate(pairs) if bits>>k&1)
        if A.bit_count()>8 or n-f-A.bit_count()>6:
            continue
        if any(image(A,s)<A for s in autos):
            continue
        B = ((1<<n)-1) ^ (A|F)
        plant = [j for j,(u,v) in enumerate(H) if A>>u&1 and B>>v&1]
        if len(plant) not in (0,2):
            continue
        stats["decorated blocks"] += 1
        if not pack(H,g,plant):
            continue
        stats["packed blocks"] += 1
        blocks[f].append((n,P,H,g,A,len(plant),2 if double else 1))

for m in range(1,10):
    trees = [nx.empty_graph(1)] if m==1 else nx.nonisomorphic_trees(m)
    for T in trees:
        if m+sum(d==1 for _,d in T.degree)>11:
            continue
        aut = [tuple(a[i] for i in range(m))
               for a in nx.algorithms.isomorphism.GraphMatcher(T,T).isomorphisms_iter()]
        color = nx.bipartite.color(T)
        mask = sum(1<<i for i in range(m) if color[i])
        seenP = set()
        for P in (mask, ((1<<m)-1)^mask):
            if P in seenP:
                continue
            seenP.update(image(P,s) for s in aut)
            G = [s for s in aut if image(P,s)==P]
            H = tuple((v,u) if P>>u&1 else (u,v) for u,v in T.edges)
            seen = set()
            for g in G:
                if g in seen or not 1<=sum(i==j for i,j in enumerate(g))<=2:
                    continue
                if any(g[g[i]]!=i for i in range(m)):
                    continue
                cent = []
                for s in G:
                    c = [0]*m
                    for i in range(m):
                        c[s[i]]=s[g[i]]
                    seen.add(tuple(c))
                    if tuple(c)==g:
                        cent.append(s)
                decorate(P,H,g,cent,False)
            if 2*m<=14:
                g = tuple(range(m,2*m))+tuple(range(m))
                # Global interchange of the copies acts trivially on A.
                decorate(P|(P<<m), H+tuple((u+m,v+m) for u,v in H), g,
                         [s+tuple(i+m for i in s) for s in G], True)

def normalize(bs):
    P=A=off=0
    H=[]; g=[]
    for n,p,h,s,a,_,_ in bs:
        P |= p<<off; A |= a<<off
        H.extend((u+off,v+off) for u,v in h)
        g.extend(j+off for j in s)
        off+=n
    fixed = [i for i in range(16) if g[i]==i]
    B = 65535 ^ (A|sum(1<<i for i in fixed))
    u,v = next((u,v) for u,v in H if A>>u&1 and B>>v&1)
    order = []
    for z,shore in ((u,A),(v,B)):
        order += [z,g[z]]
        for i,j in enumerate(g):
            if i<j and shore>>i&1 and z not in (i,j):
                order += [i,j]
    order += fixed
    assert len(set(order))==16
    s = tuple(order.index(i) for i in range(16))
    return image(P,s),tuple(sorted((s[u],s[v]) for u,v in H))

def degree_screen(P,H):
    # Ordinary high-side neighbors must lie in the same degree class.
    Q=65535^P
    fixed_edge = {z for u,v in H if min(u,v)>=14 for z in (u,v)}
    def ok(i,j):
        return i!=j and not (i<8 and 8<=j<14) and min(i,j)<14
    low_out=low_in=ex_out=ex_in=0
    for i in range(16):
        high_min=6 if i>=14 and i not in fixed_edge else 5
        if P>>i&1:
            low_out+=max(0,4-sum(ok(i,j) for j in range(16) if P>>j&1))
            if high_min>sum(v==i for u,v in H)+sum(ok(j,i) for j in range(16) if P>>j&1):
                return False
            ex_in+=high_min-4
        else:
            low_in+=max(0,4-sum(ok(j,i) for j in range(16) if Q>>j&1))
            if high_min>sum(u==i for u,v in H)+sum(ok(i,j) for j in range(16) if Q>>j&1):
                return False
            ex_out+=high_min-4
    return max(4,low_in,low_out)+max(ex_in,ex_out)<=len(H)

exchange = defaultdict(list)
for b in blocks[0]:
    exchange[b[0],b[4].bit_count(),b[5]].append(b)
cases=[]; hist=Counter()
def finish(base):
    n=sum(b[0] for b in base)
    a=sum(b[4].bit_count() for b in base)
    e=sum(b[5] for b in base)
    extras = [()] if (n,a,e)==(16,8,2) else []
    extras.extend((b,) for b in exchange.get((16-n,8-a,2-e),()))
    for extra in extras:
        bs=base+extra
        p=sum(b[1].bit_count() for b in bs)
        h=16-sum(b[6] for b in bs)
        if h<4+max(p,16-p):
            continue
        stats["packed forests with plant"]+=1
        P,H=normalize(bs)
        if degree_screen(P,H):
            cases.append((P,H))
            hist[p,h]+=1

# Every invariant tree has a fixed point (its center is fixed setwise and
# the colors forbid exchanging the ends of a central edge). At most four
# components are possible, so at most one exchanged pair can occur.
for b in blocks[2]:
    finish((b,))
for pair in combinations_with_replacement(blocks[1],2):
    finish(pair)
with NamedTemporaryFile(prefix="plant4-16-",suffix=".pickle",delete=False) as out:
    pickle.dump(cases,out)
    print("case file:",out.name)
print("block counts by number of fixed vertices:",{k:len(v) for k,v in blocks.items()})
print("counts:",dict(stats),"after degree screen:",len(cases))
print("(P count, heavy count) histogram:",sorted(hist.items()))
```
