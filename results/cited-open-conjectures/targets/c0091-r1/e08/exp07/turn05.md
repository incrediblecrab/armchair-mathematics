```python
from itertools import product
from collections import Counter
import networkx as nx

# For fixed height, an odd-width torus of width >=5 fails EVERY placement
# of the two-column repair only if its cyclic column word walks entirely
# in a de Bruijn graph of bad quadruples. The two exterior column phases
# are independent because these columns are distinct.
P = range(4)
pairs = [(a,b) for a,b in product(P,repeat=2) if a!=b]
states = list(product(pairs,repeat=2))
ix = {s:i for i,s in enumerate(states)}
N = len(states)
def build(q):
    f,g,l,r = (q>>3,(q>>2)&1,(q>>1)&1,q&1)
    L,I,J,R = 1-f,f,3-g,2+g
    A,B = [0]*N,[0]*N
    for row in states:
        c = sum(row,())
        if c[L]<2 or c[R]<2 or c[I]==c[J]: continue
        H = [0]*4
        H[L],H[I],H[J],H[R] = l,c[J],c[I],r
        opt = [[z for z in P if z!=c[i] and len({c[i^1],H[i],z})==2]
               for i in range(4)]
        for a,b,d,e in product(*opt):
            s,t = ix[((a,c[0]),(d,c[2]))],ix[((c[1],b),(c[3],e))]
            A[s] |= 1<<t
            B[t] |= 1<<s
    return tuple(A),tuple(B)
data = list(map(build,range(16)))

def compose(A,B):
    cache = {0:0}
    def image(z):
        if z not in cache:
            bit = z & -z
            cache[z] = B[bit.bit_length()-1] | image(z^bit)
        return cache[z]
    return tuple(image(z) for z in A)

def pack(A):
    return int.from_bytes(b''.join(a.to_bytes(18,'little') for a in A),'little')
def halves(k, reverse):
    # Matrix for the reversed, transposed word if reverse, so the two
    # packed matrices intersect iff the product has nonempty diagonal.
    X = [tuple(1<<j for j in range(N))]
    for _ in range(k):
        X = ([compose(A,B[0]) for A in X for B in data] if not reverse else
             [compose(B[1],A) for A in X for B in data])
    return list(map(pack,X))

for h in (3,5):
    k = h//2
    A,B = halves(k,False),halves(h-k,True)
    shift = 4*(h-k)
    fail = {(i<<shift)|j for i,a in enumerate(A)
            for j,b in enumerate(B) if not a&b}
    unit = sum(1<<(4*y) for y in range(h))
    # Bits 1 and 0 of each symbol are exterior colours. Constant column
    # phase changes toggle these along an entire column, not row by row.
    hard = {z for z in fail if all((z^(p*unit)) in fail for p in (1,2,3))}
    def columns(z):
        qs = [(z>>(4*(h-1-y)))&15 for y in range(h)]
        return tuple(sum(bit<<y for y,bit in enumerate(col)) for col in
                     zip(*[((q>>1)&1,q>>3,(q>>2)&1,1^(q&1)) for q in qs]))
    D = nx.DiGraph()
    for z in hard:
        a,b,c,d = columns(z)
        D.add_edge((a,b,c),(b,c,d))
    assert D.number_of_edges()==len(hard)
    cyclic = [D.subgraph(s) for s in nx.strongly_connected_components(D)
              if len(s)>1 or D.has_edge(next(iter(s)),next(iter(s)))]
    period_sizes = Counter((nx.algorithms.approximation.__name__ is None)
                           for _ in ())  # empty counter
    for C in cyclic:
        from math import gcd
        u = next(iter(C))
        dist = nx.single_source_shortest_path_length(C,u)
        period = 0
        for a,b in C.edges:
            period = gcd(period,dist[a]+1-dist[b])
        assert period>0
        period_sizes[period,len(C)] += 1
    print("height",h,"all row words",16**h,"fail fixed phases",len(fail),
          "fail all four phases",len(hard),"bad triples",len(D),
          "cyclic SCCs (period,size):multiplicity",sorted(period_sizes.items()),
          flush=True)

    # Count labelled square masks missed by every placement along BOTH
    # axes; no pentagon filter here. Each length-h closed walk beginning
    # at a specified triple gives one labelled sequence of h columns.
    def isbad(cols):
        return all(D.has_edge(tuple(cols[(j+t)%h] for t in (0,1,2)),
                              tuple(cols[(j+t)%h] for t in (1,2,3)))
                   for j in range(h))
    if h==5:
        lost = both = 0
        first = None
        for C in cyclic:
            for u in C:
                def walks(v,pre,n):
                    if not n:
                        if v==u:
                            yield pre
                        return
                    for t in C[v]:
                        yield from walks(t,pre+(v[0],),n-1)
                for cols in walks(u,(),h):
                    lost += 1
                    rows = [sum(((c>>y)&1)<<x for x,c in enumerate(cols))
                            for y in range(h)]
                    if isbad(rows):
                        both += 1
                        if first is None: first = cols
        print("all",1<<(h*h),"labelled 5x5 masks: fail every vertical placement",
              lost,"fail both axes",both,"first double failure",first,flush=True)
```
