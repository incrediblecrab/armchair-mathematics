```python
# Cover arbitrary choices of expansion sites, not just the previously tested chain.
# A site is either unexpanded or replaced by the two endpoints of P8 and its
# six internal sites. Only nonconsecutive sites in any one birth path can expand.
import itertools as I
from collections import Counter, defaultdict, deque
from functools import lru_cache
import networkx as nx

INF = 8  # Only walks of length <=7 are needed to reject odd girth >=9.
identity = (0, INF)
far = (INF, INF)

@lru_cache(None)
def plus(a,b):
    return min(INF,a[0]+b[0],a[1]+b[1]), min(INF,a[0]+b[1],a[1]+b[0])

def meet(a,b):
    return min(a[0],b[0]),min(a[1],b[1])

# A rooted expanded site has a dummy anchor adjacent to both endpoints.
# Its skeleton is the C9 with positions anchor=0, endpoints=1,8, interiors=2..7.
# In an enclosing graph the dummy can be mapped to EITHER actual old neighbor.
@lru_cache(None)
def bridge(i,expanded_i,j,expanded_j):
    ans = far
    for a in ((i-1,i+1) if expanded_i else (i,)):
        for b in ((j-1,j+1) if expanded_j else (j,)):
            k = (a-b)%9
            e,o = (k,9-k) if k%2==0 else (9-k,k)
            ans = meet(ans,(e,o))
    return ans

def record(D,key,val):
    old = D.get(key)
    D[key] = val if old is None else tuple((max(a,c),max(b,d)) for (a,b),(c,d) in zip(old,val))

# Projection of a local maximum to a virtual parent-site bit t:
# t=0: endpoints absent and 3 of the 6 interior vertices selected;
# t=1: select 4 on the whole P8 (at least one endpoint is then selected).
# Conversely these choices lift any old maximum with this value of t.
cycle = [m for m in range(512) if m.bit_count()==4 and not (m & ((m<<1)|(m>>8)))]
p0 = [m for m in range(512) if not (m&0b100000011) and m.bit_count()==3 and not (m & (m<<1))]
p1 = [m for m in range(512) if not (m&1) and m.bit_count()==4 and not (m & (m<<1))]
assert (len(cycle),len(p0),len(p1)) == (9,4,5)

@lru_cache(None)
def parent_traces(root,slots):
    def proj(domain):
        return tuple(sorted({sum(((m>>v)&1)<<i for i,v in enumerate(slots)) for m in domain}))
    return tuple(map(proj, (cycle,) if root else (p0,p1)))

@lru_cache(None)
def product_relation(sizes,rels):
    tot,offset = 1,0
    for s,r in zip(sizes,rels):
        tot = sum(tot << (m<<offset) for m in range(1<<s) if (r>>m)&1)
        offset += s
    return tot

@lru_cache(None)
def assemble_relation(sizes,traces,local):
    result = []
    for tr in traces:
        rel = 0
        for m in tr:
            rel |= product_relation(sizes,tuple(r[(m>>j)&1] for j,r in enumerate(local)))
        result.append(rel)
    return tuple(result)

@lru_cache(None)
def groups(sizes):
    return tuple((i,j) for i,s in enumerate(sizes) for j in range(s))

# Metric: first all pair distances among the marked ports (lex order),
# then their distances to the anchor. All stored values are UPPER bounds
# on truncated minimum parity-walk lengths, even after taking envelopes.
def make_level(previous,root):
    result = [{} for _ in range(4)]
    options = {s:[(True,r,v) for r,v in previous[s].items()] for s in (1,2,3)}
    atom = (False,(1,2),(identity,))  # represented directly at its skeleton position
    options[1] = [atom,*options[1]]
    for ng in range(1,4):
        for slots in I.combinations(range(9) if root else range(1,9),ng):
            traces = parent_traces(root,slots)
            for sizes in I.product(range(1,4),repeat=ng):
                k = sum(sizes)
                if k>3:
                    continue
                choices = [options[s] if root or 2<=v<=7 else ([atom] if s==1 else [])
                           for v,s in zip(slots,sizes)]
                port = groups(sizes)
                for cfg in I.product(*choices):
                    ex = [v for v,(e,_,_) in zip(slots,cfg) if e]
                    if any((v-w)%9 in (1,8) for v,w in I.combinations(ex,2)):
                        continue
                    relation = assemble_relation(sizes,traces,tuple(c[1] for c in cfg))
                    key = relation[0] if root else relation
                    acc = [cfg[i][2][-sizes[i]+j] for i,j in port]
                    out = []
                    for a,b in I.combinations(range(k),2):
                        (i,j),(h,l) = port[a],port[b]
                        gap = bridge(slots[i],cfg[i][0],slots[h],cfg[h][0])
                        dist = plus(plus(acc[a],gap),acc[b])
                        if i==h:
                            ix = j*(2*sizes[i]-j-1)//2+l-j-1
                            dist = meet(dist,cfg[i][2][ix])
                        out.append(dist)
                    if not root:
                        out.extend(plus(w,bridge(slots[i],cfg[i][0],0,False))
                                   for w,(i,_) in zip(acc,port))
                    record(result[k],key,tuple(out))
    return result

state = [{} for _ in range(4)]
fixedpoint = False
for height in range(1,8):
    nxt = make_level(state,False)
    print("expanded subtree height",height,"conditional relation counts",
          [len(x) for x in nxt[1:]],"metric fixed point",nxt==state,flush=True)
    if nxt==state:
        fixedpoint = True
        break
    state = nxt
sharp = make_level(state,True)[3]

pairidx = {(0,1):0,(0,2):1,(1,2):2}
perms = list(I.permutations(range(3)))
remap = {p:[sum(((m>>i)&1)<<p[i] for i in range(3)) for m in range(8)] for p in perms}
@lru_cache(None)
def orient_rel(r,p):
    return sum(((r>>j)&1)<<i for i,j in enumerate(remap[p]))
def orient_all(database):
    out = {}
    for r,metric in database.items():
        for p in perms:
            mm = tuple(metric[pairidx[tuple(sorted((p[i],p[j])))]] for i,j in pairidx)
            record(out,orient_rel(r,p),mm)
    return out
S = orient_all(sharp)

def reference():
    L = [2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1]
    inc = {2,5,6,12,14,15,17,24,29}
    H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
    g = nx.Graph()
    keep = set(range(12)) - {0,3}
    n = 12
    for i,(u,v) in enumerate(sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())):
        path = list(range(n,n+L[i]+2*(i in inc)-1))
        nx.add_path(g,[u,*path,v])
        if i in H:
            keep.update(path)
        n += len(path)
    return nx.convert_node_labels_to_integers(g.subgraph(keep),ordering="sorted")

g = reference()
maximum = []
alpha = 0
for c in nx.find_cliques(nx.complement(g)):
    if len(c)>alpha:
        maximum,alpha = [],len(c)
    if len(c)==alpha:
        maximum.append(sum(1<<v for v in c))
assert alpha==13
D = {}
for u in g:
    dist = {(u,0):0}
    q = deque(dist)
    while q:
        v,b = q.popleft()
        for w in g[v]:
            k = w,b^1
            if k not in dist and dist[v,b]<7:
                dist[k] = dist[v,b]+1
                q.append(k)
    for v in g:
        D[u,v] = tuple(dist.get((v,b),INF) for b in (0,1))
R0 = {}
for a,b,c in I.combinations(range(len(g)),3):
    r = 0
    for m in maximum:
        r |= 1<<(((m>>a)&1)|(((m>>b)&1)<<1)|(((m>>c)&1)<<2))
    record(R0,r,(D[a,b],D[a,c],D[b,c]))
R = orient_all(R0)
print("reference maximum independent sets",len(maximum),
      "oriented relations R,S",len(R),len(S),"all-height closure",fixedpoint,flush=True)

facets = [tuple(j for j in range(4) if j!=i) for i in range(4)]
def lift(s,F):
    return sum(1<<m for m in range(16)
               if (s>>sum(((m>>v)&1)<<j for j,v in enumerate(F)))&1)
def odd_bound(profiles):
    M = [[0 if i==j else INF for i in range(8)] for j in range(8)]
    for F,q in zip(facets,profiles):
        for (u,v),ds in zip(I.combinations(F,2),q):
            for p,l in enumerate(ds):
                for b in (0,1):
                    i,j = 2*u+b,2*v+(b^p)
                    M[i][j] = M[j][i] = min(M[i][j],l)
    for k in range(8):
        for i in range(8):
            for j in range(8):
                M[i][j] = min(M[i][j],M[i][k]+M[k][j])
    return min(M[i][i+1] for i in range(0,8,2))

L = [{s:lift(s,F) for s in d} for F,d in zip(facets,[R,R,S,S])]
hist = Counter()
survive = []
for a,b in I.product(R,repeat=2):
    ab = L[0][a]&L[1][b]
    for c,d in I.product(S,repeat=2):
        if not (ab & L[2][c] & L[3][d]):
            h = odd_bound([R[a],R[b],S[c],S[d]])
            hist[h] += 1
            if h==INF:
                survive.append((a,b,c,d))
print("total oriented quadruples",len(R)**2*len(S)**2,
      "conflicts by optimistic odd-distance bound",sorted(hist.items()),
      "survivors",len(survive),survive[:20])
```
