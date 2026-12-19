```python
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def edge(G,i,j):
    G[i]|=1<<j
    G[j]|=1<<i

def core(kind):
    G=[0]*13
    if kind=='crown':
        for i in range(4):
            for j in range(4):
                if i!=j: edge(G,i,4+j)
            edge(G,i,8+i); edge(G,4+i,8+i); edge(G,8+i,12)
        for i,j in combinations(range(8,12),2): edge(G,i,j)
    else:
        for i,j in combinations(range(9),2):
            if i//3==j//3 or i%3==j%3: edge(G,i,j)
        for i,m in enumerate((161,266,84),10):
            edge(G,9,i)
            for j in bits(m): edge(G,i,j)
        for i,j in list(combinations(range(10,13),2))[:kind]: edge(G,i,j)
    return G

def add(G,m):
    b=1<<len(G)
    return [s|(b if m>>i&1 else 0) for i,s in enumerate(G)]+[m]

def pathcounts(G,k):
    F=(1<<len(G))-1
    def go(x,U,d):
        z=G[x]&U
        if d==1: return z.bit_count()
        return sum(go(y,U&~G[x],d-1) for y in bits(z))
    return sum(go(x,F^(1<<x),k-1) for x in range(len(G)))//2

def anchored(G,A,B):
    n=len(G); N=[m|1<<v for v,m in enumerate(G)]
    Q=((1<<n)-1)&~(A|B)
    S=[Q&~m for m in N]
    targets={Q&~(N[a]|N[b]) for a in bits(A) for b in bits(B)}
    memo={0:0}
    def reach(m):
        if m not in memo: memo[m]=reach(m&(m-1))|N[(m&-m).bit_length()-1]
        return memo[m]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in S))
        ok=[]
        for sy in S:
            u=Q
            for t in targets:
                u &= reach(t&sy)
                if not u: break
            ok.append(u)
        T=[]
        for x,s in enumerate(S):
            for y in bits(N[x]):
                s &= ok[y]
                if not s: break
            T.append(s)
        if T==S: break
        S=T
    sizes=[(m&t).bit_count() for m in S for t in targets]
    return min(sizes),max(sizes),hist

def alternatives(G,parent):
    n=len(G); F=(1<<n)-1
    # A biclique dominating a leaf must contain its parent: even if
    # it contains the leaf, its nonempty opposite side contains the parent.
    # Put parent on the first side; enumerate maximal extensions of that role.
    H=nx.Graph()
    U=[i for i in range(n) if i!=parent]; V=[n+j for j in bits(G[parent])]
    H.add_nodes_from(U+V)
    H.add_edges_from(combinations(U,2)); H.add_edges_from(combinations(V,2))
    H.add_edges_from((i,n+j) for i in U for j in bits(G[i]&G[parent]))
    for c in nx.find_cliques(H):
        A=(1<<parent)|sum(1<<j for j in c if j<n)
        B=sum(1<<(j-n) for j in c if j>=n)
        if not B: continue
        d=A|B
        for v in bits(A|B): d|=G[v]
        if d==F: yield A,B

def free(G,k):
    n=len(G); F=(1<<n)-1; N=[m|1<<v for v,m in enumerate(G)]
    W=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims=[1]*k; dims[i]=n
        W &= np.array([F^m for m in N],dtype=np.uint64).reshape(dims)
    ix=tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    hist=[]
    while True:
        sizes=[int(s).bit_count() for s in W[ix]]
        hist.append((min(sizes),sum(sizes),sum(bool(z) for z in sizes)))
        R=np.zeros_like(W)
        for v,m in enumerate(N):
            R |= ((W>>np.uint64(v))&np.uint64(1))*np.uint64(m)
        for i in range(k):
            R=np.stack([np.bitwise_and.reduce(np.take(R,list(bits(m)),axis=i),axis=i)
                        for m in N],axis=i)
        T=W&R
        if np.array_equal(T,W): return hist
        W=T

# Forbidden footprint patterns with 1 or 2 private-leaf gadgets.
# Only store P6s using both parents in a two-gadget test; the other
# cases were excluded by the single-gadget test. k is the number of core vertices.
def rule_table(two,e):
    tabs={}
    for ns in ([1,2] if not two else [2,3,4]):
        k=6-ns; pairs=list(combinations(range(k),2)); tab={}
        # ns=3 uses the first parent's leaf; include the reversed
        # footprint rule as well to account for the second parent's leaf.
        edges=({(k,k+1)} if ns==2 else set()) if not two else (
            ({(k,k+1)} if e else set()) |
            ({(k,k+2)} if ns>=3 else set()) |
            ({(k+1,k+3)} if ns==4 else set()))
        for p in permutations(range(6)):
            if p[0]>p[-1]: continue
            pos={v:i for i,v in enumerate(p)}
            def adj(i,j): return abs(pos[i]-pos[j])==1
            if any(adj(i,j)!=((i,j) in edges) for i,j in combinations(range(k,6),2)): continue
            if any(adj(i,j) for i in range(k) for j in range(k+(2 if two else 1),6)): continue
            key=sum(1<<z for z,(i,j) in enumerate(pairs) if adj(i,j))
            m=sum(1<<i for i in range(k) if adj(i,k))
            if two:
                b=sum(1<<i for i in range(k) if adj(i,k+1))
                tab.setdefault(key,set()).update(((m,b),(b,m)))
            else: tab.setdefault(key,set()).add(m)
        tabs[k]=(pairs,tab)
    return tabs

def rules(G,tabs,two):
    for k,(pairs,tab) in tabs.items():
        for c in combinations(range(len(G)),k):
            key=sum(1<<z for z,(i,j) in enumerate(pairs) if G[c[i]]>>c[j]&1)
            if key not in tab: continue
            lift=[sum(1<<c[j] for j in bits(m)) for m in range(1<<k)]
            t=sum(1<<j for j in c)
            yield t,({(lift[a],lift[b]) for a,b in tab[key]} if two else {lift[a] for a in tab[key]})

single=rule_table(False,0)
pair=[rule_table(True,e) for e in range(2)]

def run(kind):
    G=core(kind); n=len(G); F=(1<<n)-1
    assert pathcounts(G,6)==0
    rs=list(rules(G,single,False))
    M=[m for m in range(1,F+1) if not any((t&m) in v for t,v in rs)]
    J={m:i for i,m in enumerate(M)}; t=len(M); T=(1<<t)-1
    base=nx.Graph()
    base.add_edges_from((i,j) for i,m in enumerate(G) for j in bits(m))
    perms=[]
    for f in nx.isomorphism.GraphMatcher(base,base).isomorphisms_iter():
        perms.append([J[sum(1<<f[i] for i in bits(m))] for m in M])
    # Small footprints first: if the parent, used as an anchor, covers
    # almost the whole core then adding its private leaf does little.
    hard=[]; counts=Counter(); ex={}
    def test(H,ms,e):
        key=(len(ms),e); count=counts
        count[key,'tested']+=1
        ns=[n+2*i for i in range(len(ms))]
        closed=[m|1<<v for v,m in enumerate(H)]
        for v,m in enumerate(H):
            if any(not (closed[v]>>x&1) for x in ns): continue
            if any(not (closed[v]&z) for z in closed): continue
            lo,hi,h=anchored(H,1<<v,m)
            if not lo:
                count[key,'winning star']+=1
                return
        best=None; num=0
        for A,B in alternatives(H,n):
            num+=1
            lo,hi,h=anchored(H,A,B)
            if best is None or lo<best[0]: best=(lo,hi,h,A,B)
            if not lo:
                count[key,'winning nonstar']+=1
                return
        cat='all bicliques lose' if num else 'no dominating biclique'
        count[key,cat]+=1
        if (key,cat) not in ex:
            assert pathcounts(H,6)==0
            ex[key,cat]=(ms,e,num,best,pathcounts(H,5),[(k,free(H,k)) for k in (2,3)])
        if num: hard.append((ms,e))
    seen=set()
    for i,m in enumerate(M):
        if i in seen: continue
        seen.update(p[i] for p in perms)
        test(add(add(G,m),1<<n),[m],-1)
    print('core',kind,'gateway masks',t,'Aut',len(perms),'single results',dict(counts),flush=True)
    for e in range(2):
        ok=[T]*t
        for c,forbidden in rules(G,pair[e],True):
            group={}
            for i,m in enumerate(M): group[c&m]=group.get(c&m,0)|1<<i
            for a,b in forbidden:
                if b in group:
                    for i in bits(group.get(a,0)): ok[i]&=~group[b]
        seen2=set(); admitted=0
        for i,m in enumerate(M):
            for j in bits(ok[i]&~((1<<i)-1)):
                admitted+=1
                key=i*t+j
                if key in seen2: continue
                for p in perms:
                    a,b=sorted((p[i],p[j])); seen2.add(a*t+b)
                H=add(add(G,m),1<<n)
                H=add(add(H,M[j]|(e<<n)),1<<(n+2))
                test(H,[m,M[j]],e)
        print('parent adjacency',e,'labeled unordered footprint pairs',admitted,
              'results',{str(k):v for k,v in counts.items() if k[0]==(2,e)},
              'first exceptional cases',ex,'restricted obstructions',hard[:3],flush=True)

for kind in ('crown',0,2,3):
    run(kind)
```
