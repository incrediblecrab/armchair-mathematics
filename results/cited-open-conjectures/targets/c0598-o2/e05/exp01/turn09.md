```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx

# Bound the low-degree cases directly from the required induced hexagon.
# A=N(C6)\C6; J is one connected component outside C6 union A.
# An attachment a in A separates C6 from J in C6+a+J. Rooted induced
# paths on its two sides concatenate, with a counted only once.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def longest(A, x):
    def go(i, free):
        return 1+max((go(j,free & ~A[i]) for j in bits(free&A[i])),default=0)
    return go(x,((1<<len(A))-1)^(1<<x))

def ext(A,m):
    n=len(A)
    return tuple(a|(((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def graph(A):
    g=nx.empty_graph(len(A))
    g.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    return g

C=tuple((1<<((i+1)%6))|(1<<((i-1)%6)) for i in range(6))
clen={m:longest(ext(C,m),6) for m in range(1,64)}
atlas=nx.graph_atlas_g()
small=defaultdict(list)
for g in atlas:
    if 1<=len(g)<=4 and nx.is_connected(g):
        small[len(g)].append(tuple(sum(1<<j for j in g[i]) for i in range(len(g))))

def catalog(D):
    # Mark one a touching J and let Y=N_J(a). If Y=J then |J|<=D-2.
    # Otherwise a has at least three hexagon neighbors. Since a is mixed
    # on the hexagon it begins a three-vertex path on that side. Thus no
    # P4 on the J side starts at a. Each component of J-Y is complete
    # to every y in Y which meets it, and has order <=D-1.
    seen=defaultdict(list)
    def fresh(A):
        g=graph(A)
        if not nx.is_connected(g):
            return False
        key=tuple(sorted((a.bit_count(),tuple(sorted(A[i].bit_count() for i in bits(a))))
                         for a in A))
        if any(nx.is_isomorphic(g,h) for h in seen[key]):
            return False
        seen[key].append(g)
        return True
    for s in range(1,D-1):
        for A in small[s]:
            if fresh(A):
                yield A
    for t in range(1,D-2):
        pairs=list(combinations(range(t),2))
        options=[(B,attach) for s in range(1,D) for B in small[s]
                 for attach in range(1,1<<t)]
        for code in range(1<<len(pairs)):
            A=[0]*t
            for k,(i,j) in enumerate(pairs):
                if code>>k&1:
                    A[i]|=1<<j
                    A[j]|=1<<i
            def gen(G,first):
                if len(G)>t and fresh(G):
                    yield G
                for j in range(first,len(options)):
                    B,S=options[j]
                    if any(G[i].bit_count()+len(B)>=D for i in bits(S)):
                        continue
                    if any(b.bit_count()+S.bit_count()>D for b in B):
                        continue
                    h=len(G)
                    T=list(G)+[(b<<h)|S for b in B]
                    for i in bits(S):
                        T[i]|=((1<<len(B))-1)<<h
                    yield from gen(tuple(T),j)
            yield from gen(tuple(A),0)

for D in (3,4,5):
    allowedC=[m for m,l in clen.items() if l<=5 and m.bit_count()<D]
    print("Delta",D,"hexagon masks with room for an attachment, by (size, rooted path order):",
          dict(sorted(Counter((m.bit_count(),clen[m]) for m in allowedC).items())))
    before=Counter()
    after=Counter()
    examples={}
    viable=[]
    for J in catalog(D):
        h=len(J)
        F=(1<<h)-1
        if max(longest(J,i) for i in range(h))>=6:
            continue
        before[h]+=1
        opts=[]
        for t in range(1,min(h,D-2)+1):
            for ss in combinations(range(h),t):
                m=sum(1<<i for i in ss)
                if any(J[i].bit_count()>=D for i in ss):
                    continue
                B=ext(J,m)
                ell=longest(B,h)
                if max(longest(B,i) for i in range(h))>=6:
                    continue
                # A P6 using both sides exists iff the sum is >=7.
                weights=[b.bit_count() for b in allowedC
                         if b.bit_count()+t<=D and clen[b]+ell<=6]
                if weights:
                    opts.append((m,min(weights)))
        # Every internal ordered fold must be broken by an attachment.
        req=[(i,j) for i in range(h) for j in range(h)
             if i!=j and not (J[i]&~(J[j]|1<<j))]
        if not opts or any(not any((m>>i&1) and not(m>>j&1) for m,w in opts)
                           for i,j in req):
            continue
        # Actually fit witnesses into the degrees of the J vertices.
        obligations=[tuple(k for k,(m,w) in enumerate(opts) if (m>>i&1) and not(m>>j&1))
                     for i,j in req]
        obligations.append(tuple(range(len(opts)))) # connectedness
        covered=[sum(1<<j for j,o in enumerate(obligations) if k in o)
                 for k in range(len(opts))]
        @lru_cache(None)
        def fit(need,cap):
            if not need:
                return ()
            poss=[]
            for j in bits(need):
                hit=tuple(k for k in obligations[j] if all(cap[i] for i in bits(opts[k][0])))
                if not hit:
                    return None
                poss.append(hit)
            for k in min(poss,key=len):
                m,w=opts[k]
                left=tuple(v-((m>>i)&1) for i,v in enumerate(cap))
                r=fit(need&~covered[k],left)
                if r is not None:
                    return (k,)+r
            return None
        cert=fit((1<<len(obligations))-1,tuple(D-a.bit_count() for a in J))
        if cert is None:
            continue
        after[h]+=1
        viable.append(J)
        examples[h]=(J,[opts[k] for k in cert])
        if D<=4:
            assert all(a.bit_count()==h-1 for a in J)
            if h>=2:
                # A partial attachment has one J neighbor and at least
                # three C6 neighbors. Each vertex needs a distinct such
                # attachment to avoid folding onto another clique vertex.
                assert all(m==F or (m.bit_count()==1 and w>=3) for m,w in opts)
                assert all(any(m==(1<<i) and w>=3 for m,w in opts) for i in range(h))
    print("Component types before/after attachment and fold tests:",dict(sorted(before.items())),
          dict(sorted(after.items())))
    if viable:
        print("Largest surviving local component and sample witness",
              "(adjacency masks; [(attachment mask, minimum cycle incidence)]):",examples[max(after)])
    if D<=4:
        # q=|A|, z=number of vertices outside N[C6], u=number in
        # nonsingleton components. Each singleton has at least two A
        # neighbors (minimum degree >=2). Each of the u vertices costs a
        # distinct heavy attachment, hence at least u extra C6 incidences.
        triples=[(6+q+z,q,z,u) for q in range(3*(D-2)+1)
                 for z in range(31) for u in range(z+1)
                 if 2*q+u<=6*(D-2) and 2*q+u+2*z-u<=D*q]
        print("Exact upper bound from shell incidences on fold-free order:",
              max(triples)[0],"maximizing (n,|A|,z,u):",max(triples))
```

