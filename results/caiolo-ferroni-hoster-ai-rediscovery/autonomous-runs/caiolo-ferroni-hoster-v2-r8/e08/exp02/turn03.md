```python
from math import comb
from fractions import Fraction
from itertools import combinations, accumulate
from collections import Counter, deque
from time import monotonic

def block_counts(q):
    # Construct the Baer sublines by orbit traversal in GF(q)[w]/(w^2-D).
    # Called only for prime q. Field elements a+b*w are labeled a+q*b.
    m = q*q+1
    inf = m-1
    D = next(i for i in range(2,q) if pow(i,(q-1)//2,q) == q-1)
    def mul(x,y):
        a,b = x%q,x//q
        c,d = y%q,y//q
        return (a*c+D*b*d)%q + q*((a*d+b*c)%q)
    gens = [[(x%q+1)%q + q*(x//q) for x in range(inf)]+[inf],
            [x%q + q*((x//q+1)%q) for x in range(inf)]+[inf]]
    gens += [[mul(x,c) for x in range(inf)]+[inf] for c in range(1,inf)]
    gens += [[inf]+[next(y for y in range(1,inf) if mul(x,y)==1)
                    for x in range(1,inf)]+[0]]
    first = tuple(range(q))+(inf,)
    orbit, todo = {first}, deque([first])
    while todo:
        b = todo.popleft()
        for g in gens:
            v = tuple(sorted(g[x] for x in b))
            if v not in orbit:
                orbit.add(v)
                todo.append(v)
    assert len(orbit) == q*m
    used = set()
    h = Counter()
    def insert(block):
        h[len(block)] += 1
        for t in combinations(sorted(block),3):
            assert t not in used
            used.add(t)
    insert(range(m))
    for b in orbit:
        insert([m+x for x in b])
    profiles = []
    for j in range(m):
        v = h.copy()
        v[3] = comb(2*m,3)-len(used)
        assert [v[s] for s in (m,q+1,4,3)] == [
            1,q*m,j*(m*m//4),(m-1-j)*m*m]
        profiles.append(v)
        if j == m-1:
            break
        edges = [(inf,j)]+[((j+i)%inf,(j-i)%inf) for i in range(1,m//2)]
        for a,b in edges:
            for c,d in edges:
                insert((a,b,m+c,m+d))
    assert len(used) == comb(2*m,3)
    print("Constructed and checked every triple at full retention:",q,len(used),
          "distinct sublines:",len(orbit),flush=True)
    return profiles

def flat_sum(n,h,jet):
    # Aggregate QH*=C on the actual matroid, without adding single-block deltas.
    # u[i] counts nonspanning i-sets (i>=4), each in a unique block.
    sizes = [s for s in h if s>=4 and h[s]]
    u = [sum(h[s]*comb(s,i) for s in sizes) for i in range(n+1)]
    def buf(d):
        return [0,0] if jet else [0]*(d+1)
    def add(B,p,g,w):
        if not w:
            return
        if jet:
            # At -1, Q_g has value 1 for even g, 0 otherwise;
            # its derivative is -ceil(g/2).
            if not g%2:
                B[0] += w*p[0]
                B[1] += w*p[1]
            B[1] -= w*((g+1)//2)*p[0]
        else:
            c = -w if g%2 else w
            for i,a in enumerate(p):
                y = c*a
                B[i] += y
                B[i+g+1] -= y
    def finish(B):
        if jet:
            return B
        p = list(accumulate(B))
        assert p.pop() == 0
        return p
    one = [1,0] if jet else [1]
    T = {}
    for t in range(4,max(sizes)+1):
        B = buf(t-3)
        add(B,one,t-4,1)
        w = comb(t,4)
        for i in range(4,t):
            add(B,T[i],t-i,-w)
            w = w*(t-i)//(i+1)
        T[t] = finish(B)
    S = {}
    for t in range(5,n+1):
        B = buf(t-4)
        add(B,one,t-5,comb(n,t)-u[t])
        v,w = comb(n-4,t-4),comb(t,4)
        for i in range(4,t):
            # For a spanning cyclic i-set, all v extensions span.
            if i>=5:
                add(B,S[i],t-i,-v)
            # Pairs Y subset X: Y cyclic nonspanning, X spanning.
            if i in T:
                pairs = u[i]*v-u[t]*w
                assert pairs>=0
                add(B,T[i],t-i-1,-pairs)
            v = v*(t-i)//(n-i)
            w = w*(t-i)//(i+1)
        S[t] = finish(B)
    return S[n]

def gamma(H):
    assert H == H[::-1]
    p = H[:]
    D = len(p)-1
    out = []
    for i in range(D//2+1):
        out.append(p[i])
        for k in range(D-2*i+1):
            p[i+k] -= out[-1]*comb(D-2*i,k)
    assert not any(p)
    return out

cuts5 = [(0,0),(3,49),(3,29),(3,21),(1,15),(1,12),(1,10),(3,10),
         (1,7),(1,6),(3,7),(3,6),(1,4),(3,5),(1,3),(3,4),(3,3),
         (1,1),(3,2),(1,0),(3,1),(3,0),(8,0),(32,0)]
def checkcuts(p,cuts):
    for k,(a,b) in enumerate(cuts):
        v = p[-1]
        for i,c in enumerate(p[-2::-1],1):
            v = (c << (b*i))-a*v
        assert (-1)**k*v>0

for q in (5,7,9,11,13,17,19,23,25,27):
    start = monotonic()
    m = q*q+1
    n = 2*m
    d = (n-5)//2
    if q in (5,7):
        profiles = block_counts(q)
        low,high = profiles[0],profiles[-1]
        js = list(range(m)) if q==5 else [0,m-1]
        G = {j:gamma(flat_sum(n,profiles[j],False)) for j in js}
        if q==5:
            for j,p in G.items():
                assert all((m-1)*y == (m-1-j)*a+j*b
                           for y,a,b in zip(p,G[0],G[m-1]))
                checkcuts(p,cuts5)
            print("q=5: actual-block aggregate independently passed all 23 negative-root brackets at each of 26 j",flush=True)
    else:
        low = {m:1,q+1:q*m}
        high = {**low,4:(m-1)*m*m//4}
    L = []
    for j,h in ((0,low),(m-1,high)):
        v,vp = flat_sum(n,h,True)
        assert v==0
        L.append((-1)**d*vp)
        if q in (5,7):
            assert L[-1]==G[j][-1]
    assert L[0]>L[1]>0
    jinf = Fraction((m-1)*L[0],L[0]-L[1])
    c0 = comb(n-1,4)-comb(m,4)-q*m*comb(q+1,4)
    jzero = Fraction(c0,m*m//4)
    assert m-1 < jinf < jzero
    print("q,jmax,floor(j_leading_zero),floor(j_constant_zero):",
          q,m-1,int(jinf),int(jzero),
          "exact integers?",jinf.denominator==1,jzero.denominator==1,
          "seconds:",round(monotonic()-start,2),flush=True)
    if q==5:
        print("q=5 exact exceptional parameters:",jinf,jzero,flush=True)
```
