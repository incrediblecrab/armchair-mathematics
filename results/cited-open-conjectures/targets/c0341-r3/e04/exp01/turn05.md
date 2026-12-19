```python
from collections import Counter
import networkx as nx
import numpy as np

def run(G, name):
    G = nx.convert_node_labels_to_integers(G, ordering="sorted")
    n = len(G)
    E = sorted(tuple(sorted(e)) for e in G.edges())
    m = len(E)
    full = (1 << m) - 1
    planar, emb = nx.check_planarity(G)
    assert planar
    face, faces = {}, []
    for u,v in E:
        for i,j in ((u,v),(v,u)):
            if (i,j) not in face:
                f = emb.traverse_face(i,j)
                for s,t in zip(f,f[1:]+f[:1]):
                    face[s,t] = len(faces)
                faces.append(tuple(f))
    nf = len(faces)
    assert nf == m-n+2 and m <= 32
    keep = (1 << (nf-1))-1
    gen = [((1<<face[u,v]) ^ (1<<face[v,u])) & keep for u,v in E]
    si = np.arange(keep+1,dtype=np.int32)
    dist = np.full(keep+1,100,dtype=np.int16)
    dist[0] = 0
    for g in gen:
        np.minimum(dist,1+dist[si ^ g],out=dist)
    K = 1 << (n-1)
    tmax = (m-n-2)//2
    reps = np.flatnonzero((dist>=2)&(dist<=tmax)).astype(np.int32)
    # Quotient face-syndrome vectors by actual graph automorphisms.
    # These three-connected plane graphs have a unique facial system.
    face_index = {frozenset(f):i for i,f in enumerate(faces)}
    actions = set()
    for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        actions.add(tuple(face_index[frozenset(p[v] for v in f)] for f in faces))
    stab = np.zeros(len(reps),dtype=np.int16)
    for act in sorted(actions):
        # A basis element toggles face j AND the omitted face.
        basis = [((1<<act[j]) ^ (1<<act[-1])) & keep for j in range(nf-1)]
        image = np.zeros(len(reps),dtype=np.int32)
        for start in range(0,nf-1,8):
            w = min(8,nf-1-start)
            lut = np.zeros(1<<w,dtype=np.int32)
            for j in range(w):
                lut[1<<j:2<<j] = lut[:1<<j] ^ basis[start+j]
            image ^= lut[(reps>>start) & ((1<<w)-1)]
        stab += (image==reps)
        take = reps<=image
        reps,stab = reps[take],stab[take]
    orbit = len(actions)//stab
    assert np.all(stab*orbit==len(actions))
    assert int(orbit.sum()) == np.count_nonzero((dist>=2)&(dist<=tmax))

    cuts = np.zeros(K,np.uint32)
    h = np.full(K,n-m,np.int16)
    for v in range(n-1):
        star = sum(1<<i for i,e in enumerate(E) if v in e)
        cuts[1<<v:2<<v] = cuts[:1<<v] ^ star
        h[1<<v:2<<v] = h[:1<<v] + G.degree(v)-2
    ah = np.abs(h)
    ids = np.arange(K,dtype=np.int32)
    lut = np.fromiter((i.bit_count() for i in range(65536)),np.int16)
    def pop(x):
        return lut[x & 65535] + lut[x >> 16]

    initial, margins, unresolved = Counter(), Counter(), Counter()
    witnesses = []
    min_cert = None
    for syndrome,mult in zip(map(int,reps),map(int,orbit)):
        tau = int(dist[syndrome])
        # Every profile with this syndrome is B = complement(cut(U)) XOR P,
        # where P is one minimum dual T-join.
        P = 0
        z = syndrome
        while z:
            i = next(i for i,g in enumerate(gen) if dist[z^g] == dist[z]-1)
            P ^= 1<<i
            z ^= gen[i]
        J = cuts ^ P
        cost = pop(J)
        assert P.bit_count()==tau==int(cost.min())
        lo = max(2,(7*tau-m+n+2+4)//5)
        U = ids[ah<=tau-lo]
        # d(U) = min_Z (|P XOR cut(Z)| - |h(U XOR Z)|).
        # Each early deletion uses an explicit terminal-set witness.
        for Z in np.argsort(cost,kind="stable")[:48]:
            if len(U)<=3:
                break
            U = U[cost[Z]-ah[U^Z]>=lo]
        groups = {}
        for u in U:
            d = int(np.min(cost-ah[ids^u]))
            if d >= lo:
                b = full ^ int(cuts[u]) ^ P
                groups.setdefault(d,[]).append(b)
        for d,bs in groups.items():
            initial[d,tau-d] += mult*len(bs)
            def thin(order,t):
                r = full
                c = cost.copy()
                for i in order:
                    bit = 1<<i
                    if np.any(J[c==t] & bit):
                        continue
                    r ^= bit
                    c -= ((J>>i)&1).astype(np.int16)
                assert int(pop(J & r).min()) >= t
                return r
            certs = []
            for t in range(d,tau+1):
                for order in (range(m),reversed(range(m))):
                    certs.append((thin(order,t),t))
            for b in bs:
                def bound(r,t):
                    return (n+(b & (full^r)).bit_count()-r.bit_count()+7*t-5*d+1)//2
                val = max(bound(r,t) for r,t in certs)
                if val<0:
                    for t in range(d,tau+1):
                        r = thin(sorted(range(m),key=lambda i:(-((b>>i)&1),i)),t)
                        val = max(val,bound(r,t))
                margins[val] += mult
                a = (n+b.bit_count()-d)//2
                if min_cert is None or val<min_cert[0]:
                    min_cert = (val,b,a,d,tau,syndrome)
                if val<0:
                    unresolved[d,tau-d] += mult
                    if len(witnesses)<8:
                        witnesses.append((b,a,d,tau))
    print(name,"n,m",n,m,"all profiles",1<<m,"face actions",len(actions),
          "eligible syndrome orbits",len(reps),flush=True)
    print("first-prune survivors (d,tau-d)",sorted(initial.items()),
          "all-k lower bounds on A-kd",sorted(margins.items()),
          "unresolved",sorted(unresolved.items()),flush=True)
    print("minimum certificate example (bound,B,a,d,tau,syndrome)",min_cert,
          "unresolved examples",witnesses,flush=True)
    if witnesses:
        print("edge order",E,flush=True)

for name,G in [
    ("icosahedron",nx.icosahedral_graph()),
    ("cuboctahedron",nx.line_graph(nx.cubical_graph())),
    ("truncated tetrahedron",nx.truncated_tetrahedron_graph()),
    ("hexagonal bipyramid",nx.join_trees if False else
     nx.compose(nx.cycle_graph(6),nx.complete_bipartite_graph(6,2))),
]:
    run(G,name)
```
