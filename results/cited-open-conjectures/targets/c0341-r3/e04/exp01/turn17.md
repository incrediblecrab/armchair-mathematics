```python
from collections import Counter
import networkx as nx

# Verify exact fractional chromatic numbers, not just independence ratios,
# for the one-unit misses. Keep a second certificate for every degree-two
# vertex y: a homomorphism to C_(2k+1) in which y's neighbors coincide.
def mask(i,b,p):
    return sum(1 << ((i+2*j) % p) for j in range(b))

def take(bits,count):
    out = 0
    for _ in range(count):
        assert bits
        t = bits & -bits
        bits ^= t
        out |= t
    return out

def path_coloring(L,R,p,b,k):
    # A two-edge step may exchange at most p-2b elements of a b-set.
    full = (1<<p)-1
    seq = [L]
    for _ in range(k):
        old = seq[-1]
        r = min((old & R).bit_count(),p-2*b)
        new = (old ^ take(old & R,r)) | take(full ^ (old | R),r)
        seq.extend((take(full ^ (old | new),b),new))
    assert not seq[-1] & R
    return seq+[R]

def check(G,C,flex,k):
    n,M = len(G),2*k+1
    a = (k*n+1)//M
    assert k*n-M*a==-1
    assert len(C)==n and all(z.bit_count()==a and z.bit_length()<=n for z in C)
    assert all(not C[u] & C[v] for u,v in G.edges())
    # Since n colors each occur at most alpha=a, each must occur exactly a.
    assert all(sum((z>>i)&1 for z in C)==a for i in range(n))
    assert set(flex)=={v for v in G if G.degree(v)==2}
    for v,h in flex.items():
        x,y = G[v]
        assert h[x]==h[y] and len(h)==n
        assert all((h[u]-h[w]) % M in (1,M-1) for u,w in G.edges())

def start(k):
    g,M = 2*k+3,2*k+1
    G = nx.cycle_graph(g)
    C = [mask(i,k+1,g) for i in range(g)]
    flex = {}
    for y in G:
        h = [0]*g
        h[y] = 1
        for j in range(M+1):
            h[(y+1+j)%g] = j%M
        flex[y] = h
    check(G,C,flex,k)
    return G,C,flex

def expand(G,C,flex,k,y):
    # Replace degree-two y by twins with the same old neighbors, joined
    # by a private path of length M. For every choice of old vertices
    # outside y, the optimal contribution increases by EXACTLY k:
    # if neither neighbor is chosen, the whole path contributes k+1;
    # otherwise both endpoints are blocked and its interior contributes k.
    M,n = 2*k+1,len(G)
    a = C[0].bit_count()
    u,v = G[y]
    H = G.copy()
    P = [y]+list(range(n,n+M))
    z = P[-1]
    H.add_edges_from(zip(P,P[1:]))
    H.add_edges_from(((u,z),(v,z)))
    # An odd cycle avoiding the new path maps to an odd closed walk in G.
    # A cycle using it has length >=M+2, attained by returning via u.
    h = flex[y]
    c = h[u]
    assert c==h[v]
    W,A = n+M,a+k
    D = [old | (mask(i,k,M)<<n) for old,i in zip(C,h)] + [0]*M
    L = C[y] | (mask(c+1,k,M)<<n)
    R = C[y] | (mask(c-1,k,M)<<n)
    assert (L & R).bit_count()==A-1==k*(W-2*A)
    for vertex,col in zip(P,path_coloring(L,R,W,A,k)):
        D[vertex] = col

    nf = {}
    for s,old in flex.items():
        if s not in (u,v,y):
            nf[s] = old+[(old[y]+j)%M for j in range(1,M+1)]
    for j in range(1,M):
        q = h.copy()+[0]*M
        q[y] = (c+1)%M
        for i in range(1,M+1):
            q[P[i]] = (q[P[i-1]] + (1 if i!=j else -1)) % M
        assert q[z]==(c-1)%M
        nf[P[j]] = q
    check(H,D,nf,k)
    return H,D,nf

def og(G):
    D = nx.Graph()
    for u,v in G.edges():
        D.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
    return min(nx.shortest_path_length(D,(u,0),(u,1)) for u in G)

def tjoin_edges(G):
    ok,emb = nx.check_planarity(G)
    assert ok
    face,T,seen = {},[],set()
    nf = 0
    for u in G:
        for v in G[u]:
            if (u,v) in seen:
                continue
            f = emb.traverse_face(u,v,seen)
            for x,y in zip(f,f[1:]+f[:1]):
                face[x,y] = nf
            if len(f)%2:
                T.append(nf)
            nf += 1
    dual = nx.Graph()
    for u,v in G.edges():
        dual.add_edge(face[u,v],face[v,u],edge=(u,v))
    complete,paths = nx.Graph(),{}
    for i,f in enumerate(T):
        pp = nx.single_source_shortest_path(dual,f)
        for g in T[i+1:]:
            complete.add_edge(f,g,weight=len(pp[g])-1)
            paths[frozenset((f,g))] = pp[g]
    mat = nx.min_weight_matching(complete,weight="weight")
    assert len(mat)*2==len(T)
    B = set()
    for f,g in mat:
        p = paths[frozenset((f,g))]
        for x,y in zip(p,p[1:]):
            B.symmetric_difference_update([dual[x][y]["edge"]])
    H = G.copy()
    H.remove_edges_from(B)
    assert nx.is_bipartite(H) and len(B)==sum(complete[f][g]["weight"] for f,g in mat)
    return B

for k in (1,2,3,4,7):
    G,C,F = start(k)
    checks = Counter()
    for t in range(17):
        checks["complete coloring incidences"] += len(G)*C[0].bit_count()
        checks["auxiliary fold homomorphisms"] += len(F)
        if t in (0,3,8,16):
            d = t+1
            W,A = len(G),C[0].bit_count()
            assert (W,A)==((2*k+1)*d+2,k*d+1)
            assert G.number_of_edges()==(2*k+3)*d and og(G)==2*k+3
            B = tjoin_edges(G)
            assert len(B)==d
            print("k,t",k,t,"exact chi_f = W/A",f"{W}/{A}",
                  "tau=d",len(B),"gap to target",f"1/{k*A}",flush=True)
        if t<16:
            # Alternate local and distant expansion sites. The coloring and
            # extremality recurrences do not depend on this choice.
            vs = sorted(F)
            G,C,F = expand(G,C,F,k,vs[(t*t+3*t+1)%len(vs)])
    print("verified",k,dict(checks),flush=True)

# For EVERY odd subdivision of any of these base graphs at a new k'=k+s,
# the T-join inequality gives m+2X >= (2k'+3)d, so X>=s*d. Equality
# is realized by adding 2s on each edge of B. Verify an explicit example
# by expanding actual paths, not just summing their specified lengths.
G,C,F = start(1)
y = 0
for t in range(8):
    oldn = len(G)
    G,C,F = expand(G,C,F,1,y)
    y = oldn
B = tjoin_edges(G)
for K in (2,3,5,11):
    H = G.copy()
    for u,v in sorted(B):
        H.remove_edge(u,v)
        path = [u]+list(range(len(H),len(H)+2*(K-1)))+[v]
        H.add_edges_from(zip(path,path[1:]))
    W,A = len(H),C[0].bit_count()+(K-1)*len(B)
    assert nx.check_planarity(H)[0] and og(H)==2*K+3 and K*W-(2*K+1)*A==-1
    print("single k=1 critical base, t=8; target k",K,
          "exact minimum X",(K-1)*len(B),"W,A",W,A,"odd girth",og(H),flush=True)
```
