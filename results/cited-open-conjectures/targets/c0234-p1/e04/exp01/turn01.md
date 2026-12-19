```python
from itertools import product, combinations
from math import gcd
from sympy import factorint

class Field:
    def __init__(self, q):
        (p, d), = factorint(q).items()
        mod = {4:(1,1), 8:(1,1,0), 9:(1,0), 16:(1,1,0,0),
               64:(1,1,0,0,0,0)}.get(q, ())
        assert d == 1 or len(mod) == d
        self.q, self.p = q, p
        digits = [tuple(x // p**i % p for i in range(d)) for x in range(q)]
        def enc(v):
            return sum((c % p)*p**i for i,c in enumerate(v))
        def mul(x,y):
            v = [0]*(2*d-1)
            for i,a in enumerate(x):
                for j,b in enumerate(y):
                    v[i+j] += a*b
            for i in range(2*d-2,d-1,-1):
                for j,c in enumerate(mod):
                    v[i-d+j] -= c*v[i]
            return enc(v[:d])
        self.A = [[enc([a+b for a,b in zip(x,y)]) for y in digits] for x in digits]
        self.M = [[mul(x,y) for y in digits] for x in digits]
        self.N = [row.index(0) for row in self.A]
        self.I = [None]+[row.index(1) for row in self.M[1:]]

def matchsets(m):
    return [t for j in range(2,m//2+1) for t in combinations(range(m),j)
            if all((i+1)%m not in t for i in t)]

def monomial(F,z,sets):
    A,M = F.A,F.M
    sums = [0]*(len(z)//2+1)
    for x in z:
        sums[1] = A[sums[1]][x]
    if sums[1]: return False
    for t in sets:
        v = 1
        for i in t: v = M[v][z[i]]
        sums[len(t)] = A[sums[len(t)]][v]
    return not any(sums)

def allseeds(F,m):
    A,N = F.A,F.N
    sets = matchsets(m)
    for mid in product(range(1,F.q),repeat=m-2):
        u = 1
        for x in mid: u = A[u][x]
        if u:
            z = (1,)+mid+(N[u],)
            if monomial(F,z,sets): yield z

def family(F,m):
    A,M,N,I,p = F.A,F.M,F.N,F.I,F.p
    two = A[1][1]
    for t in range(1,F.q):
        if m == 4:
            if p == 2:
                yield (1,t,1,t)
                continue
            if t in (1,N[1]): continue
            d = M[A[1][t]][I[A[t][N[1]]]]
            yield (1,t,N[M[t][d]],d)
        elif m == 5:
            if not A[1][t]: continue
            x = M[t][I[A[1][t]]]
            y = N[A[1][x]]
            if y: yield (1,t,N[t],x,y)
        elif p == 2:
            x = M[M[t][t]][t]
            y = A[A[1][t]][x]
            if t != 1 and y: yield (1,t,t,A[t][1],1,x,y)
        else:
            B,D = A[t][1], A[1][M[two][I[t]]]
            den = A[two][N[M[t][t]]]
            if not B or not D or not den: continue
            x = M[M[two][M[B][B]]][I[den]]
            y = N[A[1][x]]
            if y: yield (1,B,N[M[B][D]],D,1,x,y)

def lifts(F,z):
    A,M,N,I,q = F.A,F.M,F.N,F.I,F.q
    m = len(z)
    total = [0,0,0,0]   # split scales, projective fixed points, legal scales, legal points
    example = None
    for s in range(1,q):
        v = [N[M[s][x]] for x in z]
        a,b,c,d = 1,0,0,1
        det = 1
        for x in v:
            a,b,c,d = A[N[a]][M[x][c]], A[N[b]][M[x][d]], a,b
            det = M[det][N[x]]
        assert A[a][d] == (N[1] if m%2 else 1)
        assert A[M[a][d]][N[M[b][c]]] == det
        roots = [u for u in range(q) if
                 A[A[M[c][M[u][u]]][M[A[d][N[a]]][u]]][N[b]] == 0]
        nf = len(roots)+(c==0)   # infinity fixed iff c=0
        total[0] += nf>0
        total[1] += nf
        legal = 0
        for u in roots:
            bs = []
            curr = u
            for x in v:
                if curr in (0,N[1]): break
                bs.append(curr)
                curr = A[N[1]][M[x][I[curr]]]
            if len(bs) != m: continue
            assert curr == u
            legal += 1
            if example is None: example = (z,s,tuple(bs))
        total[2] += legal>0
        total[3] += legal
    return total,example

def replay(F,word,k):
    A,M,N = F.A,F.M,F.N
    L,R = [0]*(k+1),[0]*(k+1)
    vertices = set()
    for j,w in enumerate(word):
        assert w
        side = j%2
        v,other = (R,L) if side else (L,R)
        vertices.add((side,tuple(v)))
        v[0] = A[v[0]][w]
        for i in range(2,k+1):
            rhs = M[R[0]][L[i-2]] if i%4>=2 else M[L[0]][R[i-2]]
            v[i] = A[rhs][N[other[i]]]
            if i==2 and not side: L[1] = L[2]
        assert L[1]==L[2] and R[1]==0
        assert all(A[L[i]][R[i]] == (M[R[0]][L[i-2]] if i%4>=2 else M[L[0]][R[i-2]])
                   for i in range(2,k+1))
    assert not any(L+R) and len(vertices)==len(word)
    return len(vertices)

def certificate(F,ex):
    z,s,bs = ex
    A,M,N,I = F.A,F.M,F.N,F.I
    zz = tuple(x for b in bs for x in (N[A[1][b]], b, 1))
    # Independent trace calculation over F[X], not a matching-subset enumeration.
    def step(top,off,x):
        return [A[a][b] for a,b in zip([0]+top,off+[0])], [M[x][v] for v in top]+[0]
    a,b,c,d = [1],[0],[0],[1]
    for x in zz:
        a,b = step(a,b,x)
        c,d = step(c,d,x)
    n = len(zz)
    assert [A[v][u] for v,u in zip(a,d)] == [0]*n+[1]
    w = [1]
    for x in zz[:-1]: w.append(I[M[w[-1]][x]])
    h = M[w[-1]][zz[-1]]
    if n%2: tail = [M[x][h if j%2 else I[h]] for j,x in enumerate(w)]
    else:
        assert h == N[1]
        tail = [N[x] for x in w]
    sizes = [replay(F,w+tail,k) for k in (2*n-5,2*n-4)]
    return (s,bs[0],z,tuple(w),h,sizes)

def bounded(q,m):
    # Number of eigenpairs before exclusions >= q-2-(gcd(m,q-1)-1)*sqrt(q)
    # by Jacobi sums for y(1-y)=prod(z)*s^m. A bad orbit hits zero.
    # Per cyclic position the zero-return numerator is s times a nonzero
    # continuant of degree <= floor((m-1)/2) after removing that factor.
    t = q-2-m*((m-1)//2)
    return t>0 and t*t>(gcd(m,q-1)-1)**2*q

failures = []
for m in (4,5,7):
    exceptional = [q for q in range(4,76) if len(factorint(q))==1 and not bounded(q,m)]
    print("m",m,"outside uniform sufficient bound",exceptional,flush=True)
    for q in sorted(set(exceptional)|{4,5,7,8,9,11}):
        F = Field(q)
        census = q<=11
        seeds = allseeds(F,m) if census else family(F,m)
        ct = [0]*6  # normalized seeds, liftable seeds, then the four lifts() totals
        first = None
        for z in seeds:
            assert all(z) and monomial(F,z,matchsets(m))
            stats,ex = lifts(F,z)
            ct[0] += 1
            ct[1] += ex is not None
            for i,v in enumerate(stats,2): ct[i] += v
            if first is None and ex is not None: first = certificate(F,ex)
            if not census and first: break
        if not first: failures.append((q,m))
        print("q",q,"census" if census else "family prefix",ct,
              "certificate (s,b0,z,half,h,distinct)",first,flush=True)
print("needs unrestricted half-word test:",failures)
```
