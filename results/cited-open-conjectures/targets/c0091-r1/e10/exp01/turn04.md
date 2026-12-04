```python
import itertools as I
import numpy as np
import networkx as nx

# All data are rebuilt in this run. Track rows are (inside, outside).
E = list(I.permutations(range(4), 2))
idx = {p:i for i,p in enumerate(E)}
pairs = list(I.combinations(range(4), 2))
Z = 12**4
digits = np.array(list(I.product(range(12), repeat=4)), dtype=np.int16)
inside = np.array([a for a,b in E])[digits]
outside = np.array([b for a,b in E])[digits]
weights = [1728,144,12,1]
C, pred = [], []
for i,j in pairs:
    k,l = sorted(set(range(4))-{i,j})
    C.append((inside[:,i]!=inside[:,j]) & (inside[:,k]!=inside[:,l]))
    # For output (b,x),(d,y), enumerate every predecessor (a,b),(c,d).
    pr = np.full((4,Z), Z, dtype=np.int32)
    for z in range(Z):
        b,x = E[digits[z,i]]
        d,y = E[digits[z,j]]
        if b==d: continue
        aa = [a for a in range(4) if a!=b and len({a,d,x})==2]
        cc = [c for c in range(4) if c!=d and len({c,b,y})==2]
        assert len(aa)==len(cc)==2
        for u,(a,c) in enumerate(I.product(aa,cc)):
            pr[u,z] = z + (idx[a,b]-int(digits[z,i]))*weights[i] + (idx[c,d]-int(digits[z,j]))*weights[j]
    pred.append(pr)

def act(f,t):
    f = np.append(f,False)
    a,b,c,d = pred[t]
    return (f[a] | f[b]) | (f[c] | f[d])

for t,(i,j) in enumerate(pairs):
    for s,(k,l) in enumerate(pairs):
        q = act(C[s],t)
        crossed = len({i,j}&{k,l})==1
        assert np.array_equal(q,(inside[:,i]!=inside[:,j]) if crossed else C[t])
print("Invariant-cylinder transitions certified:",36,"; cylinder sizes:",[int(x.sum()) for x in C],flush=True)

def core():
    g=nx.Graph([(0,1)])
    for w,(u,v) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
        g.add_edges_from([(u,w),(w,v)])
    return g
def shapes():
    h=core(); nx.add_cycle(h,range(9,14))
    j=nx.Graph()
    for c in [(0,1,2),(5,8,9),(3,6,4,7)]: nx.add_cycle(j,c)
    sh=[]
    for tag,g,joins in [('H',h,[(i,i+5) for i in range(4,9)]),('J',j,[(0,3),(1,4),(2,5),(6,8),(7,9)])]:
        g.add_edges_from(joins)
        for inds in I.combinations(range(5),3):
            s=g.copy(); s.remove_edges_from(joins[i] for i in inds)
            if nx.is_connected(s) and not any(nx.is_isomorphic(s,o) for _,o in sh):
                sh.append((tag+''.join(map(str,inds)),s))
    for name,g,t in [('P',nx.cycle_graph(5),0),('K02',core(),4),('K23',core(),8)]:
        n=len(g); nx.add_cycle(g,[n,n+1,n+2]); g.add_edge(t,n); sh.append((name,g))
    return sh

# Labelled four-palette enumeration with the two idle pairs pinned
# to (0,1),(1,0). The unused colours 2 and 3 are not identified.
def fibre(g,p):
    adj=[list(g[v]) for v in range(len(g))]
    col=[-1]*len(g)
    col[p[4]],col[p[5]]=0,1
    extern={p[4]:1,p[5]:0}
    order=[]
    while len(order)+2<len(g):
        v=max((v for v,a in enumerate(col) if a<0),
              key=lambda v:(sum(col[u]>=0 for u in adj[v]),len(adj[v]),-v))
        order.append(v); col[v]=0
    for v in order: col[v]=-1
    f=np.zeros(Z,dtype=bool)
    def good(u):
        a=[col[w] for w in adj[u]]
        if u in extern: a.append(extern[u])
        return len(a)<3 or -1 in a or len(set(a))==2
    def dfs(d):
        if d==len(order):
            opts=[]
            for v in p[:4]:
                a,b=(col[w] for w in adj[v])
                opts.append([idx[col[v],x] for x in range(4) if x!=col[v] and len({a,b,x})==2])
            for a,b,c,e in I.product(*opts): f[((a*12+b)*12+c)*12+e]=True
            return
        v=order[d]
        for x in range(4):
            if any(col[w]==x for w in adj[v]): continue
            col[v]=x
            if all(good(w) for w in adj[v]): dfs(d+1)
            col[v]=-1
    if all(good(w) for w in range(len(g))): dfs(0)
    return f

# A suffix cylinder, once covered, survives every continuation. First test
# whether any reversed shore order could miss one. Only the partition of
# the four active ports into two pairs matters for this particular test.
alls=shapes()
rev=np.array([idx[b,a] for a,b in E])
revrows=(rev[digits]*weights).sum(axis=1)
fixed=[]
for name,g in alls:
    ports=sorted(v for v,d in g.degree if d==2)
    lo=Z; hi=0; zero=0
    for k,l in I.combinations(ports,2):  # swapping idle ports is the palette swap 0 <-> 1
        p=[v for v in ports if v not in (k,l)]+[k,l]
        f=fibre(g,p)
        if p==ports: fixed.append((name,f.copy()))
        # Reversing the idle pairs is again equivalent to 0 <-> 1.
        back=f[revrows]
        ns=[int((back & C[t]).sum()) for t in (0,1,2)]
        lo=min(lo,*ns); hi=max(hi,*ns); zero+=ns.count(0)
    print(name,"45 right-order/matching tests; intersection min/max",lo,hi,"empty",zero,flush=True)

def kernel(seed,m):
    a=[seed]
    for _ in range(m): a=[act(x,t) for x in a for t in range(6)]
    n=len(a)
    for rnd in range(1,101):
        b=[x.copy() for x in a]
        for w,x in enumerate(a):
            for t in range(6):
                e=(w*6+t)%n
                if b[e].any(): b[e] &= act(x,t)
        nn=[int(x.sum()) for x in b]
        if min(nn)==0: return ("empty component",rnd,min(nn),max(nn))
        if all(np.array_equal(x,y) for x,y in zip(a,b)): return ("fixed",rnd,min(nn),max(nn))
        a=b
    return ("not stabilized",rnd,min(nn),max(nn))

for name,f in fixed:
    if name not in ("P","H012","J013","K02"): continue
    print(name,"common suffix kernels",[(m,kernel(f,m)) for m in (1,2)],flush=True)
    # Exact first-hit distribution; branches stop only on containment, not
    # on an orbit count or on a single row shared with a cylinder.
    counts=[]
    def walk(b,d):
        if d==4: return
        for t in range(6):
            q=act(b,t)
            if not np.any(C[t] & ~q): counts[d][0]+=1
            else:
                counts[d][1]+=1; walk(q,d+1)
    counts=[[0,0] for _ in range(4)]
    walk(f,0)
    print(name,"prefix (first cylinder hit, still live) at lengths 1..4:",counts,flush=True)
```
