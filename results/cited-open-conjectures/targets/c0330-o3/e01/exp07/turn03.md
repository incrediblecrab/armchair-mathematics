```python
from itertools import combinations
from collections import Counter
from math import comb, ceil
import networkx as nx

# Anchor at a vertex v of minimum G-degree s+1. In J=complement(G),
# A=N_J(v) has size d=m-2; W is the remaining s+1 vertices.
# No universal vertices of G: a strict witness with a universal vertex
# reduces, at the same m, to a strict witness at s-1.
def labels(d, t):
    # All maps A -> {unused, 0,...,t-1} hitting every W label,
    # modulo permutations of W. Each a can have at most one W-neighbor
    # in J, because the missing G-edge va needs a common s-clique.
    def rec(seq, used):
        if used+d-len(seq) < t:
            return
        if len(seq)==d:
            yield seq
            return
        for x in range(-1,min(used+1,t)):
            yield from rec(seq+(x,),max(used,x+1))
    yield from rec((),0)

def add(J,i,j):
    J[i] |= 1<<j
    J[j] |= 1<<i

def missing_pairs_have_centers(J,s):
    n=len(J)
    full=(1<<n)-1
    G=[full ^ z ^ (1<<i) for i,z in enumerate(J)]
    def clique(Z,k):
        if k<=1:
            return Z.bit_count()>=k
        while Z.bit_count()>=k:
            b=Z&-Z
            Z ^= b
            if clique(Z & G[b.bit_length()-1],k-1):
                return True
        return False
    return all(clique(G[i]&G[j],s) for i,j in combinations(range(n),2)
               if J[i]>>j&1)

def exact(J,s):
    n=len(J)
    full=(1<<n)-1
    def witness():
        # Complement on retained vertices must embed in P4 plus s isolates.
        for omit in combinations(range(n),n-s-4):
            keep=full ^ sum(1<<i for i in omit)
            active=[i for i in range(n) if (keep>>i)&1 and J[i]&keep]
            deg=sorted((J[i]&keep).bit_count() for i in active)
            if deg in ([],[1,1],[1,1,2],[1,1,1,1],[1,1,2,2]):
                # Last degree sequence necessarily gives a 4-vertex path.
                return omit,tuple(active)
    if witness() is not None:
        return False
    cert={}
    for i,j in combinations(range(n),2):
        if J[i]>>j&1:
            J[i]^=1<<j
            J[j]^=1<<i
            r=witness()
            add(J,i,j)
            if r is None:
                return False
            cert[i,j]=r
    return cert

atlas=nx.graph_atlas_g()
for m in (5,7,9):
    d=m-2
    threshold=comb(m,2)-(m+3)//2+1
    counts=Counter()
    for s in range(4,d+1):
        t=s+1
        L=list(labels(d,t)) if t<=d else []
        # Every a needs an s-clique in W avoiding its J-neighbors.
        # Thus J[W] has a vertex cover of size at most one. If it has
        # exactly one edge, W vertices off that edge would be isolates
        # in J. For >=2 edges only the star hub can meet A, so the star
        # must span W. Its degree bounds s<=d. If W is independent,
        # nonisolation of W requires t<=d.
        for F in atlas:
            if len(F)!=d:
                continue
            # F=G[A]. All spokes between the two joined factors, and all
            # distinguished-vertex incidents, are allowed by this relaxation.
            base=d+comb(d,2)-F.number_of_edges()
            if base+d<threshold:
                continue
            J0=[0]*(1+d+t)
            for i in range(d):
                add(J0,0,i+1)
            for i,j in combinations(range(d),2):
                if not F.has_edge(i,j):
                    add(J0,i+1,j+1)
            def examine(J,kind):
                if max(z.bit_count() for z in J)>d:
                    return
                counts[s,kind,"under RHS"]+=1
                if not missing_pairs_have_centers(J,s):
                    return
                counts[s,kind,"common cliques"]+=1
                cert=exact(J,s)
                if cert:
                    e=comb(len(J),2)-sum(map(int.bit_count,J))//2
                    print("STRICT",s,m,e,"G edges",
                          [(i,j) for i,j in combinations(range(len(J)),2)
                           if not J[i]>>j&1],"repair retained-set complements",cert,
                          flush=True)
                    raise SystemExit
            for seq in L:
                if base+d-seq.count(-1)<threshold:
                    continue
                J=J0.copy()
                for i,x in enumerate(seq):
                    if x>=0:
                        add(J,i+1,1+d+x)
                examine(J,"independent")
            for h in range(d-s+1):
                if base+s+h<threshold:
                    continue
                for attached in combinations(range(d),h):
                    J=J0.copy()
                    for x in range(1,t):
                        add(J,d+1,d+1+x)
                    for i in attached:
                        add(J,d+1,i+1)
                    examine(J,"star")
    q=m-4
    # Repair of any J-edge leaves q deleted vertices and at most
    # four J-edges off them (the three optional pairs plus the repair).
    print("m",m,"strict J-edge threshold",threshold,"necessary Delta(J) interval",
          (ceil((threshold-4)/q),m-2),"anchored Delta=m-2 counts",dict(sorted(counts.items())),
          flush=True)
```
