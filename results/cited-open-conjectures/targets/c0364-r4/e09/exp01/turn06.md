```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import accumulate, combinations, combinations_with_replacement, islice, product
from time import monotonic
import ctypes as ct
from ctypes.util import find_library
import networkx as nx

# Extend the same two diagonal tests to central ranks 3 and 4. Remove
# input determinant twists before looking for indecomposable generators.
start = monotonic()
r = 8
b = ((6,6,6,3,1,1),(7,5,5,2,2,2),(8,8,8,5,5,5,5,1,1))
bm = Counter({((),(5,),(5,)):2, ((1,),(),(1,)):2, ((3,),(2,),(5,)):1,
              ((6,),(2,),(8,)):2, ((6,),(7,),(8,5)):1})

def plus(*Bs):
    return tuple(tuple(sorted((h for B in Bs for h in B[k]),reverse=True)) for k in range(3))

assert plus(*bm.elements()) == b

def bits(s):
    while s:
        v = s & -s
        yield v.bit_length()-1
        s -= v

def part(a):
    return tuple(x for x in a if x)

def original(B,M=1):
    return tuple(tuple(sum(M*h >= i for h in a) for i in range(1,r*M+1)) for a in B)

def tableaux(L,C,N):
    n = len(N)
    if sum(L)+sum(C)!=sum(N) or any(x>y for x,y in zip(L,N)):
        return
    C = part(C)
    m = len(C)
    def walk(i,u,prev,T):
        if i==n:
            if u==C:
                yield T
            return
        need = N[i]-L[i]
        k = min(m,i+1)
        caps = [min(C[j]-u[j],u[j-1]-u[j] if j else need) for j in range(k)]
        tail = [0]*(k+1)
        for j in reversed(range(k)):
            tail[j] = tail[j+1]+caps[j]
        def fill(j,rem,room,a):
            if rem>tail[j]:
                return
            if j==k:
                if not rem:
                    v = a+(0,)*(m-k)
                    yield from walk(i+1,tuple(x+y for x,y in zip(u,v)),v,T+(v,))
                return
            for z in range(max(0,rem-tail[j+1]),min(room,rem,caps[j])+1):
                yield from fill(j+1,rem-z,room-z+prev[j],a+(z,))
        yield from fill(0,need,L[i-1]-L[i] if i else need,())
    yield from walk(0,(0,)*m,(0,)*m,())

@lru_cache(100000)
def basecount(B):
    return sum(1 for _ in islice(tableaux(*original(B)),4))

@lru_cache(180000)
def small(L,C,N):
    # All three arguments are padded to the same central rank.
    n = len(N)
    if sum(L)+sum(C)!=sum(N) or any(max(x,y)>z for x,y,z in zip(L,C,N)):
        return 0
    if n==1:
        return 1
    if n==2:
        j = L[0]+C[0]-N[0]
        return int(0<=j<=min(L[0]-L[1],C[0]-C[1]))
    if n==3:
        A,B = N[0]-L[0],N[1]-L[1]
        gap = L[1]-L[2]
        lo = max(0,C[2],A+B-C[0],B-L[0]+L[1])
        hi = min(B,C[1],A,A+B-C[1],gap+A+B-C[0],gap+A+2*B-C[0]-C[1])
        return min(2,max(0,hi-lo+1))
    return sum(1 for _ in islice(tableaux(L,C,N),2))

def shapes(n,lo=0,hi=r):
    return [a[::-1] for a in combinations_with_replacement(range(lo,hi+1),n)]

control = shapes(3,0,3)
for L,C,N in product(control,repeat=3):
    if sum(L)+sum(C)==sum(N):
        assert small(L,C,N)==sum(1 for _ in islice(tableaux(L,C,N),2))

@cache
def splits(a,k):
    return sorted({(tuple(a[i] for i in I),tuple(a[j] for j in range(len(a)) if j not in I))
                   for I in combinations(range(len(a)),k)})

def decomposable(L,C,N):
    for k in range(1,len(N)//2+1):
        for a,x in splits(L,k):
            for d,y in splits(C,k):
                size = sum(a)+sum(d)
                for v,w in splits(N,k):
                    if sum(v)==size and small(a,d,v) and small(x,y,w):
                        return True
    return False

@cache
def sq(a):
    return sum(v*v for v in Counter(a).values())

def primitive_pool(n):
    if n==1:
        return {(part((p,)),part((q,)),(p+q,)) for p,q in product(range(r+1),repeat=2)
                if 0<p+q<=r}
    inputs = [a for a in shapes(n) if a[-1]==0]
    targets = defaultdict(list)
    for N in shapes(n,1):
        targets[sum(N),sq(N)].append(N)
    pool = set()
    for L,C in combinations_with_replacement(inputs,2):
        # 2<E,E> = sum of the three squared-multiplicity sums minus n^2.
        # An indecomposable semistable boundary admitting only a point of
        # moduli must be stable and real, so its Euler form is one.
        for N in targets[sum(L)+sum(C),n*n+2-sq(L)-sq(C)]:
            if any(max(x,y)>z for x,y,z in zip(L,C,N)) or decomposable(L,C,N):
                continue
            if small(L,C,N)!=1:
                continue
            for s in range(r-N[0]+1):
                for t in range(r-N[0]-s+1):
                    a,d,v = (part(tuple(z+k for z in f)) for f,k in ((L,s),(C,t),(N,s+t)))
                    pool.update(((a,d,v),(d,a,v)))
    return pool

@cache
def flags(B):
    n = len(B[2])
    l,m,v = original(B)
    return n,(l[::-1],m[::-1],tuple(n-z for z in v))

@cache
def arrows(B,C):
    n,X = flags(B)
    m,Y = flags(C)
    e = n*m+sum(x*(y-z) for a,d in zip(X,Y) for x,y,z in zip(a,d,d[1:]+(m,)))
    u = int(B==C)-e
    assert u>=0,(B,C,e)
    return u

def eliminate(A,v):
    assert not A[v][v]
    ix = [i for i in range(len(A)) if i!=v]
    return [[A[i][j]+A[i][v]*A[v][j] for j in ix] for i in ix]

def quotient(A,d):
    k = len(d)
    if not k:
        return 0
    G = nx.DiGraph()
    G.add_nodes_from(range(k))
    G.add_edges_from((i,j) for i,j in product(range(k),repeat=2) if A[i][j])
    cc = list(map(sorted,nx.strongly_connected_components(G)))
    if len(cc)>1:
        return sum(quotient([[A[i][j] for j in s] for i in s],[d[i] for i in s]) for s in cc)
    if k==1:
        z = A[0][0]
        return 0 if not z else d[0] if z==1 else 1+(z-1)*d[0]**2
    for v in range(k):
        inc = sum(d[i]*A[i][v] for i in range(k))
        out = sum(d[i]*A[v][i] for i in range(k))
        if not A[v][v] and d[v]>=min(inc,out):
            return quotient(eliminate(A,v),d[:v]+d[v+1:])
    return 1+sum(A[i][j]*d[i]*d[j] for i,j in product(range(k),repeat=2))-sum(z*z for z in d)

def dimensions(gs):
    growing = set(gs)
    W = sorted(bm.keys() | growing)
    A = [[arrows(x,y) for y in W] for x in W]
    d1 = quotient(A,[bm[x]+int(x in growing) for x in W])
    threshold = 0
    while growing:
        v = next(j for j,y in enumerate(W) if y in growing and
                 all(x not in growing or not A[i][j] for i,x in enumerate(W)))
        x = W[v]
        threshold = max(threshold,sum(A[i][v]*bm[y] for i,y in enumerate(W))-bm[x])
        growing.remove(x)
        A = eliminate(A,v)
        W.pop(v)
    return d1,quotient(A,[bm[x] for x in W]),threshold

def model(B,M,T=None):
    L,C,N = original(B,M)
    n = len(N)
    rb = [0]+list(accumulate(v-l for v,l in zip(N,L)))
    cb = [0]+list(accumulate(C))
    k,S = 0,{}
    for i,j in product(range(n+1),repeat=2):
        v,z = -1,0
        if i and j:
            if i==n:
                z = cb[j]
            elif j>=i:
                z = rb[i]
            else:
                v,k = k,k+1
        S[i,j] = v,z
    ineq = []
    def add(c,*terms):
        coeff = Counter()
        for z,i,j in terms:
            v,w = S[i,j]
            c += z*w
            if v>=0:
                coeff[v] += z
        ineq.append((tuple(sorted((i,z) for i,z in coeff.items() if z)),c))
    for i,j in product(range(1,n+1),repeat=2):
        if j<=i:
            add(0,(1,i,j),(-1,i-1,j),(-1,i,j-1),(1,i-1,j-1))
        if i>=2:
            add(L[i-2]-L[i-1],(1,i-1,j-1),(-1,i-2,j-1),(-1,i,j),(1,i-1,j))
        if j>=2:
            add(0,(1,i-1,j-1),(-1,i-1,j-2),(-1,i,j),(1,i,j-1))
    if T is None:
        return k,ineq
    w,byletter = [0]*k,[0]*n
    for i,row in enumerate(T,1):
        for j,z in enumerate(row):
            byletter[j] += z
        for j,z in enumerate(accumulate(byletter),1):
            v,c = S[i,j]
            if v>=0:
                w[v] = z
            else:
                assert z==c
    return tuple(c+sum(z*w[i] for i,z in a) for a,c in ineq)

@cache
def slack(B,M):
    T = next(tableaux(*original(B,M)))
    sl = model(B,M,T)
    assert min(sl)>=0
    return sl

@cache
def tightmask(B,M):
    return sum(1<<j for j,z in enumerate(slack(B,M)) if not z)

lib = ct.CDLL(find_library("isl"))
ptr = ct.c_void_p
def fn(name,rest,*args):
    f = getattr(lib,"isl_"+name)
    f.restype,f.argtypes = rest,list(args)
    return f
ctx = fn("ctx_alloc",ptr)()
read = fn("set_read_from_str",ptr,ptr,ct.c_char_p)
subset = fn("set_is_subset",ct.c_int,ptr,ptr)
free = fn("set_free",ptr,ptr)

@cache
def seedmodel(M):
    return model(b,M)

def islset(k,ineq):
    constraints = {}
    for a,c in ineq:
        if a or c<0:
            constraints[a] = min(c,constraints.get(a,c))
    eq = [str(c)+''.join('%+d*x%d'%(z,v) for v,z in a)+' >= 0' for a,c in constraints.items()]
    text = '{ ['+','.join('x%d'%i for i in range(k))+'] : '+(' and '.join(eq) or '1=1')+' }'
    P = read(ctx,text.encode())
    assert P
    return P

baseP = {}
for M,expected in [(1,3),(2,6)]:
    assert sum(1 for _ in tableaux(*original(b,M)))==expected
    baseP[M] = islset(*seedmodel(M))

@cache
def noextra(M,mask):
    k,ineq = seedmodel(M)
    P = islset(k,[ineq[i] for i in bits(mask)])
    res = subset(P,baseP[M])
    free(P)
    assert res>=0
    return bool(res)

def terminal(gs,M):
    mask = (1<<len(seedmodel(M)[1]))-1
    for g in gs:
        mask &= tightmask(g,M)
    return noextra(M,mask)

def finite(gs,M,t):
    k,ineq = seedmodel(M)
    shifts = [slack(g,M) for g in gs]
    P = islset(k,[(a,c+t*sum(u[j] for u in shifts)) for j,(a,c) in enumerate(ineq)])
    res = subset(P,baseP[M])
    free(P)
    assert res>=0
    return bool(res)

def union_count(ms):
    def canonical(masks):
        out = []
        for s in sorted(set(masks),key=int.bit_count,reverse=True):
            if not any((s&w)==s for w in out):
                out.append(s)
        return tuple(sorted(out))
    @cache
    def rec(ms):
        if not ms:
            return 0
        if len(ms)==1:
            return 1<<ms[0].bit_count()
        common = ms[0]
        for s in ms[1:]:
            common &= s
        if common:
            return (1<<common.bit_count())*rec(tuple(s^common for s in ms))
        freq = Counter(i for s in ms for i in bits(s))
        v = 1<<min(freq,key=lambda i:abs(2*freq[i]-len(ms)))
        return rec(canonical(s&~v for s in ms))+rec(canonical(s^v for s in ms if s&v))
    return rec(canonical(ms))

def test(types,maxrank):
    types = sorted(types)
    G = nx.Graph()
    G.add_nodes_from(range(len(types)))
    for i,j in combinations(range(len(types)),2):
        if basecount(plus(b,types[i],types[j]))==3:
            G.add_edge(i,j)
    parents = [sum(1<<i for i in s) for s in nx.find_cliques(G)]
    inc = [sum(1<<i for i,x in enumerate(types) if arrows(x,y)) for y in types]
    @cache
    def cyclic(s):
        while s:
            src = sum(1<<i for i in bits(s) if not inc[i]&s)
            if not src:
                return True
            s ^= src
        return False
    todo,seen,leaves,bad = parents[:],set(),set(),set()
    while todo:
        s = todo.pop()
        if s in seen:
            continue
        seen.add(s)
        if not cyclic(s):
            leaves.add(s)
            continue
        h = s
        for i in bits(s):
            if cyclic(h^(1<<i)):
                h ^= 1<<i
        if h not in bad:
            bad.add(h)
            g = plus(*(types[i] for i in bits(h)))
            assert basecount(g)>=2 and basecount(plus(b,g))==4
        todo.extend(s^(1<<i) for i in bits(h))
    maxima = sorted((s for s in leaves if not any(s!=w and s&w==s for w in leaves)),
                    key=lambda s:(-s.bit_count(),s))
    print("central rank <=",maxrank,"pair-compatible pairs",G.number_of_edges(),
          "maximal acyclic supports",dict(Counter(s.bit_count() for s in maxima)),
          "verified cycle obstructions",dict(Counter(s.bit_count() for s in bad)),flush=True)
    hist,good = Counter(),[]
    for s in maxima:
        if monotonic()-start>271:
            break
        gs = tuple(types[i] for i in bits(s))
        d1,de,t0 = dimensions(gs)
        e2 = terminal(gs,2)
        hist[d1,de,6 if e2 else "7+"] += 1
        if de==2 and e2:
            good.append(s)
        else:
            e1 = terminal(gs,1)
            print("flagged support",gs,"dimensions",d1,de,t0,"H1 eventually exactly three?",e1,
                  "H2 eventually exactly six?",e2,flush=True)
            for t in sorted({1,max(1,t0)}):
                h1three,h2six = finite(gs,1,t),finite(gs,2,t)
                print("actual t",t,"H1=3",h1three,"H2=6",h2six,flush=True)
                if h1three and (not h2six or (d1 if t==1 else de)>=3):
                    print("candidate conjugate partitions",plus(b,*(gs*t)),flush=True)
                    return
    print("central rank <=",maxrank,"finished",sum(hist.values()),"/",len(maxima),
          "(d1,eventual d,eventual H2)",dict(hist),"triangular supports",union_count(good),
          "out of",union_count(maxima),"including empty; seconds",round(monotonic()-start,1),flush=True)

types = set()
for n in range(1,5):
    pool = primitive_pool(n)
    keep = {g for g in pool if basecount(plus(b,g))==3}
    assert all(arrows(g,g)==0 for g in keep)
    if n<=2:
        assert (len(pool),len(keep))=={1:(44,16),2:(252,9)}[n]
    types.update(keep)
    print("central rank",n,"primitive real pool",len(pool),"single survivors",len(keep),
          "seconds",round(monotonic()-start,1),flush=True)
    if n>=3:
        print("new survivor types:",sorted(keep),flush=True)
        test(types,n)
    if monotonic()-start>260:
        break
for P in baseP.values():
    free(P)
fn("ctx_free",None,ptr)(ctx)
```
