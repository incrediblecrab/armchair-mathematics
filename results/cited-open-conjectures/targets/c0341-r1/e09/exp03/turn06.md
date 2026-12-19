```python
from collections import deque
from fractions import Fraction
from itertools import combinations
import networkx as nx

# Follow one repeatable expansion history. At each step the next expansion
# vertex is the penultimate vertex of the new private path.
def take(mask, count):
    ans = 0
    for _ in range(count):
        assert mask
        b = mask & -mask
        ans |= b
        mask ^= b
    return ans

def cyclic_colors(i, a, b):
    return sum(1 << ((i+2*j) % a) for j in range(b))

def odd_girth(G):
    best = 2*len(G)+1
    for root in G:
        q = deque([(root,0)])
        seen = {(root,0)}
        while q:
            u,d = q.popleft()
            if d+1 >= best:
                continue
            for v in G[u]:
                par = (d+1)&1
                if v == root and par:
                    best = d+1
                    q.clear()
                    break
                if (v,par) not in seen:
                    seen.add((v,par))
                    q.append((v,d+1))
    return best

def independence(G):
    # Exact binary max-sum elimination, separate from the expansion recurrence.
    H = G.copy()
    factors = [((u,v),(0,0,0,-len(G)-1)) for u,v in G.edges]
    factors += [((v,),(0,1)) for v in G]
    base = 0
    while H:
        v = min(H,key=H.degree.__getitem__)
        N = tuple(H[v])
        assert len(N) <= 8
        pos = {w:i for i,w in enumerate((v,)+N)}
        use = [(tuple(pos[w] for w in sc),table) for sc,table in factors if v in sc]
        factors = [(sc,table) for sc,table in factors if v not in sc]
        def val(s):
            return sum(tab[sum(((s>>j)&1)<<i for i,j in enumerate(scope))]
                       for scope,tab in use)
        new = [max(val(2*s),val(2*s+1)) for s in range(1<<len(N))]
        if N:
            factors.append((N,new))
        else:
            base += new[0]
        H.add_edges_from(combinations(N,2))
        H.remove_node(v)
    return base

def run(k, checkpoints):
    L = 2*k+1
    B = nx.cycle_graph(5)
    F = [(2,3)]
    nxt = -1
    def extras():
        nonlocal nxt
        ans = list(range(nxt,nxt-2*(k-1),-1))
        nxt -= 2*(k-1)
        return ans
    W = [0,1,2]+extras()+[3,4]
    H = nx.cycle_graph(W)
    a,b = len(W),k+1
    colors = {w:cyclic_colors(i,a,b) for i,w in enumerate(W)}
    h = {w:i%L for i,w in enumerate(W)}  # map to C_L, locally folded at v
    v = 0
    for t in range(1,max(checkpoints)+1):
        assert (a,b,len(H),len(B)) == (L*t+2,k*t+1,L*t+2,3*t+2)
        assert all(m.bit_count()==b and m.bit_length()<=a for m in colors.values())
        assert all(not(colors[x]&colors[y]) and (h[x]-h[y])%L in (1,L-1)
                   for x,y in H.edges)
        x,y = H[v]
        assert h[x]==h[y] and set(B[v])=={x,y}
        if t in checkpoints:
            planar,emb = nx.check_planarity(B)
            assert planar and max(dict(B.degree()).values())<=4
            seen = set()
            faces = [emb.traverse_face(i,j,seen) for i,j in emb.edges() if (i,j) not in seen]
            assert len(faces)==2*t and all(len(P)==5 for P in faces)
            assert len(F)==t
            stretched = {frozenset(e) for e in F}
            assert all(sum(frozenset(e) in stretched for e in zip(P,P[1:]+P[:1]))==1
                       for P in faces)
            A,AH = independence(B),independence(H)
            D = t*(k-1)
            g = odd_girth(H)
            assert A==t+1 and AH==A+D==b and g==L+2
            assert nx.check_planarity(H)[0]
            print("k,t,seed A,D,odd girth,exact chi_f,gap:",
                  k,t,A,D,g,Fraction(a,b),Fraction(L,k)-Fraction(a,b),flush=True)
        if t==max(checkpoints):
            break

        z = len(B)
        B.add_edges_from([(x,z),(y,z),(v,z+1),(z+1,z+2),(z+2,z)])
        F.append((v,z+1))
        path = [v]+extras()+[z+1,z+2,z]
        assert len(path)==L+1
        H.add_edges_from([(x,z),(y,z)])
        nx.add_path(H,path)

        # Append an L:k coloring. Since x and y have the same image, one
        # of its L colors is spare at {x,v,y}. Make the duplicate differ
        # from v by one color using that spare.
        colors = {u:S | (cyclic_colors(h[u],L,k)<<a) for u,S in colors.items()}
        a,b = a+L,b+k
        palette = (1<<a)-1
        spare = take(palette & ~(colors[x]|colors[v]|colors[y]),1)
        S = colors[v]
        T = colors[z] = (S ^ take(S,1)) | spare
        slack = a-2*b
        assert (S&T).bit_count()==k*slack
        for j in range(k):
            # Two edges can exchange slack colors. After k exchanges the
            # current set is disjoint from T, allowing the last edge.
            out = take(S&T,slack)
            into = take(palette & ~(S|T),slack)
            U = (S^out)|into
            colors[path[2*j+1]] = take(palette & ~(S|U),b)
            colors[path[2*j+2]] = S = U
        assert not S&T

        # Independently extend the auxiliary C_L map, keeping a fold at
        # the NEXT expansion vertex. Traverse L-2 edges of the long arc,
        # then append a two-edge backtrack.
        d = 1 if (h[x]-h[v])%L==1 else -1
        for j in range(1,L-1):
            h[path[j]] = (h[v]-j*d)%L
        h[path[-2]] = (h[v]+3*d)%L
        h[z] = (h[v]+2*d)%L
        v = z+2

for k, checkpoints in [(1,(5,32)),(2,(5,6,7,32,64)),
                       (3,(5,6,7,32,64)),(5,(9,32)),(9,(9,32))]:
    run(k,checkpoints)
```
