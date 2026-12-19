```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

# X is independent and N(b)=X. Each component of G-N[b] is Petersen.
# An exit with label a in a component misses exactly the four pairs
# containing a. They are independent, so b-x-u-v-w cannot be induced.
def make(h, slopes):
    pairs = list(combinations(range(5), 2))
    funcs = list(product(slopes, range(5)))
    labels = [('b',)] + [('x',s,d) for s,d in funcs]
    labels += [('y',i,j,k) for i in range(h) for j,k in pairs]
    ix = {v:i for i,v in enumerate(labels)}
    A = [0]*len(ix)
    def edge(p,q):
        u,v = ix[p],ix[q]
        A[u] |= 1<<v
        A[v] |= 1<<u
    for s,d in funcs:
        x = ('x',s,d)
        edge(('b',),x)
        for i in range(h):
            for j,k in pairs:
                if (s*i+d)%5 not in (j,k):
                    edge(x,('y',i,j,k))
    for i in range(h):
        for p,q in combinations(pairs,2):
            if set(p).isdisjoint(q):
                edge(('y',i,*p),('y',i,*q))
    # (b,c,z,r,x_b,x_c); changing the intercept of x_b toggles x_b-x_c.
    seeds = [tuple(ix[v] for v in [('b',),('x',0,0),('y',0,2,3),
                                    ('y',0,0,1),('x',0,d),('y',0,2,4)])
             for d in (2,3)]
    for e,p in enumerate(seeds):
        target = {(0,1),(1,2),(2,3),(3,4),(3,5),(0,4),(1,5)}
        if e: target.add((4,5))
        assert all(bool(A[p[i]] >> p[j] & 1) == ((i,j) in target)
                   for i,j in combinations(range(6),2))
    return A,seeds

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def pathinfo(A):
    def walks(p,open_):
        if len(p)==5:
            yield p
        else:
            u = p[-1]
            for v in bits(A[u] & open_):
                yield from walks(p+(v,),open_ & ~(A[u] | (1<<u)))
    U = (1<<len(A))-1
    rooted = sum(1 for _ in walks((0,),U^1))
    other = next((p for i in range(1,len(A)) for p in walks((i,), U^(1<<i))),None)
    return rooted,other

def fixed(A):
    n = len(A)
    U = (1<<n)-1
    B = tuple(row|(1<<i) for i,row in enumerate(A))
    L = tuple(tuple(bits(b)) for b in B)
    pos = list(combinations_with_replacement(range(n),2))
    S = [[U & ~(a|b) for b in B] for a in B]
    rounds = [sum(S[i][j].bit_count() for i,j in pos)]
    while True:
        reach = {}
        K = [[0]*n for _ in A]
        for i,j in pos:
            m = S[i][j]
            if m not in reach:
                a = 0
                for v in bits(m):
                    a |= B[v]
                reach[m] = a
            K[i][j] = K[j][i] = reach[m]
        T = [row.copy() for row in S]
        for i,j in pos:
            m = S[i][j]
            for u in L[i]:
                for v in L[j]:
                    m &= K[u][v]
                if not m: break
            T[i][j] = T[j][i] = m
        if T==S: break
        S = T
        rounds.append(sum(S[i][j].bit_count() for i,j in pos))
    return S,rounds,Counter(S[i][j].bit_count() for i,j in pos)

def test(h,slopes):
    A,seeds = make(h,slopes)
    paths = pathinfo(A)
    assert paths[0]==0
    S,rounds,hist = fixed(A)
    req = []
    for b,c,z,r,xb,xc in seeds:
        req.append(tuple(bool(S[i][j] >> v & 1)
                         for i,j,v in ((b,c,r),(c,z,xb),(b,z,xc))))
    print('h,slopes',h,slopes,'n,m',len(A),sum(a.bit_count() for a in A)//2,
          'rootP5,otherP5',paths,'fixed trajectory',rounds,'row histogram',sorted(hist.items()),
          'seed tuples',seeds,'required survivors',req,flush=True)
    return all(map(all,req))

# First check the separating-code construction, then check whether the
# same two rooted obstructions already occur with fewer vertices.
test(3,tuple(range(5)))
for h,slopes in [(1,(0,)),(2,(0,)),(2,(0,1)),(3,(0,)),(3,(0,1))]:
    if test(h,slopes):
        break
```
