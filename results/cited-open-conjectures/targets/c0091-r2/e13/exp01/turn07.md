```python
# Search for order-lowering certificates on small cyclic shores. The test is
# over labelled local contexts, not just endpoint colour orbits: at a distinct
# outside port its colour p is fixed and its missing neighbour has a list L.
from itertools import product, permutations, combinations
from functools import cache
from collections import Counter
import networkx as nx

K=range(4)
ctx=tuple((p,tuple(sorted(L))) for p in K for L in combinations(set(K)-{p},2))
assert len(ctx)==12
@cache
def contexts(k):
    # Quotient *only* by simultaneous colour permutations, never by port
    # permutations (different attachments to the same shore can matter).
    trans=[[ctx.index((s[p],tuple(sorted(s[a] for a in L)))) for p,L in ctx]
           for s in permutations(K)]
    left=set(product(range(12),repeat=k)); reps=[]
    while left:
        t=left.pop()
        orbit={tuple(row[i] for i in t) for row in trans}
        reps.append(min(orbit)); left.difference_update(orbit)
    return tuple(sorted(reps))

def signature(G,ports):
    n=len(G);k=len(ports)
    assert sorted(G)==list(range(n)) and all(G.degree(v)+ports.count(v)==3 for v in G)
    # First enumerate valid labelled (inside ends, outside ends) words.
    ins=[tuple(G[v]) for v in range(n)]
    roles=[[i for i,t in enumerate(ports) if t==v] for v in range(n)]
    pat=set()
    for c in product(K,repeat=n):
        if any(c[u]==c[v] for u,v in G.edges): continue
        opts=[]
        for v in range(n):
            seen={c[u] for u in ins[v]}
            opts.append([t for t in product(K,repeat=len(roles[v]))
                         if c[v] not in t and len(seen|set(t))==2])
        if not all(opts):continue
        for opt in product(*opts):
            p=[-1]*k
            for v in range(n):
                for i,a in zip(roles[v],opt[v]):p[i]=a
            pat.add((tuple(c[v] for v in ports),tuple(p)))
    return pat

def profile(k,pat,perm=None):
    if perm is None:perm=tuple(range(k))
    # For p fixed, store a bit for each feasible word of k inside ends.
    d={}
    def pack(t):
        val=0
        for x in t:val=4*val+x
        return val
    for a,b in pat:
        a=tuple(a[i] for i in perm); b=tuple(b[i] for i in perm)
        d[b]=d.get(b,0)|(1<<pack(a))
    ans=0
    for i,(p,L,mask) in enumerate(context_rows(k)):
        if d.get(p,0)&mask:ans|=1<<i
    return ans
@cache
def context_rows(k):
    rows=[]
    for t in contexts(k):
        p,L=zip(*(ctx[i] for i in t))
        mask=0
        for a in product(*L):
            v=0
            for x in a:v=v*4+x
            mask|=1<<v
        rows.append((p,L,mask))
    return rows

# List every connected simple cubic patch on at most six vertices with three
# or four outgoing incidences. Include repeated inside terminals. Record all
# distinct ways of orienting a replacement relative to a target, but hold a
# canonical port ordering on each target.
patches={3:[],4:[]}
for G in nx.graph_atlas_g():
    if not len(G) or len(G)>6 or not nx.is_connected(G) or max(dict(G.degree()).values())>3:continue
    ports=tuple(v for v in G for _ in range(3-G.degree(v)))
    k=len(ports)
    if k not in patches:continue
    pat=signature(G,ports)
    if not pat:continue
    code=nx.to_graph6_bytes(G,header=False).strip().decode()
    masks={}
    for s in permutations(range(k)):
        m=profile(k,pat,s)
        masks.setdefault(m,tuple(ports[j] for j in s))
    target=profile(k,pat)
    patches[k].append((len(G),code,ports,target,masks))
for k,lib in patches.items():
    print("outside ports, context orbits, nonempty patches:",k,len(contexts(k)),len(lib))
    results=Counter()
    for n,code,ports,target,masks in lib:
        hits=[(nr,cr,order) for nr,cr,pr,tr,ms in lib if nr<n
              for m,order in ms.items() if not (m & ~target)]
        results[n,bool(hits)]+=1
        print("target",code,ports,"order",n,"accepts",target.bit_count(),
              "of",len(contexts(k)),"smaller sufficient replacement",min(hits,default=None))
    print("counts by (target order, reducible):",dict(results))

# Explicitly check which two-cut shards the previous census settles by
# allowing *any* smaller replacement, also the direct closing edge. A direct
# closure can be parallel exactly when the two outside ports are adjacent.
# In that case peel those two vertices onto the small side; the remaining
# cut either still has two distinct opposite ports or there is a bridge.
words=("0011","0012","0110","0112","0120","0122","0123")
def bit(w):
    a=tuple(dict.fromkeys(w))
    return 1<<words.index(''.join(str(a.index(t)) for t in w))
contexts2={sum(set(bit((x,y,p,q)) for x,y in product(X,Y)))
           for (p,X),(q,Y) in product(ctx,repeat=2)}
def accept(m):return {h for h in contexts2 if h&m}
M={4:{3},6:{60,92,127},8:{120,124,127},10:{3,63,99,107,115,123,124,127},
   12:{60,124,127},14:{120,123,124,127}}
for s in (4,6,8,10,12):
    for m in sorted(M[s]):
        # Order 24: all FF-free graphs pass. Orders 20 and 18 are usable
        # only with suitable exclusion of the listed exceptions; here use
        # order 20 (all FF-free pass) and 24, plus compatibility at 12+14.
        options=[]
        for t,ms in M.items():
            if t<s and 26-s+t in (20,24):
                options.extend((t,r) for r in ms if accept(r)<=accept(m))
        if 26-s==20 and m&4: options.append((0,"direct, if simple"))
        if s==12 and all(any(m&(1<<i) and r&bit(w[2:]+w[:2])
                              for i,w in enumerate(words)) for r in M[14]):
            options.append((14,"every opposite shore"))
        print("cut",s,26-s,"mask",m,"certificates",options)
```
