```python
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p, c_int
from ctypes.util import find_library
from functools import cache
from itertools import combinations, islice
from time import monotonic
import networkx as nx
import numpy as np

# Close the rank-eight diagonal test with all 37 types from the
# unbounded-rank generator search, including the three rank-five types.
start = monotonic()
r = 8
types = sorted([
    ((),(1,),(1,)), ((),(2,),(2,)), ((),(5,),(5,)), ((),(8,),(8,)),
    ((1,),(),(1,)), ((1,),(2,),(3,)), ((1,),(3,),(4,)), ((1,),(4,),(5,)),
    ((1,),(7,),(8,)), ((2,),(2,),(4,)), ((2,),(3,),(5,)), ((3,),(2,),(5,)),
    ((4,),(2,),(5,1)), ((5,),(),(5,)), ((6,),(),(6,)), ((6,),(2,),(7,1)),
    ((6,),(2,),(8,)), ((6,),(7,),(8,5)), ((6,1),(5,),(7,5)),
    ((6,1),(5,1),(8,5)), ((6,1),(6,),(8,5)), ((6,2),(5,),(8,5)),
    ((7,),(2,),(8,1)), ((7,1),(5,),(8,5)), ((8,),(),(8,)),
    ((5,),(7,2),(8,5,1)), ((6,),(6,2),(8,5,1)), ((6,),(7,2),(8,6,1)),
    ((6,1,1),(5,2),(8,5,2)), ((6,3),(5,),(8,5,1)),
    ((6,3,1),(5,3),(8,5,5)), ((6,4,1),(5,2),(8,5,5)),
    ((6,2),(5,2),(8,5,1,1)), ((6,3),(4,2),(8,5,1,1)),
    ((6,3),(5,2,2),(8,5,3,1,1)), ((6,6,3,1,1),(5,5,2),(8,8,5,5,3)),
    ((6,3),(7,5,2),(8,8,5,1,1)),
])
bm = Counter({((),(5,),(5,)):2, ((1,),(),(1,)):2, ((3,),(2,),(5,)):1,
              ((6,),(2,),(8,)):2, ((6,),(7,),(8,5)):1})

def join(*Bs):
    return tuple(tuple(sorted((x for B in Bs for x in B[j]),reverse=True)) for j in range(3))

b = join(*bm.elements())
assert b == ((6,6,6,3,1,1),(7,5,5,2,2,2),(8,8,8,5,5,5,5,1,1))
assert len(set(types)) == 37 and set(bm) <= set(types)

def bits(s):
    while s:
        h = s & -s
        yield h.bit_length()-1
        s ^= h

@cache
def original(B,M):
    return tuple(tuple(sum(M*h>=i for h in a) for i in range(1,r*M+1)) for a in B)

def tableaux(B,M=1):
    L,C,N = original(B,M)
    n = len(N)
    m = sum(x>0 for x in C)
    C = C[:m]
    if sum(L)+sum(C)!=sum(N) or any(x>y for x,y in zip(L,N)):
        return
    used = [0]*m
    prev = [0]*m
    def walk(i,old,T):
        if i==n:
            if tuple(used)==C:
                yield T
            return
        need = N[i]-L[i]
        k = min(i+1,m)
        cap = [min(C[j]-used[j],used[j-1]-used[j] if j else need) for j in range(k)]
        tail = [0]*(k+1)
        for j in reversed(range(k)):
            tail[j] = tail[j+1]+cap[j]
        a = [0]*m
        def fill(j,rem,room):
            if rem>tail[j]:
                return
            if j==k:
                if not rem:
                    for h in range(k): used[h]+=a[h]
                    yield from walk(i+1,a,T+(tuple(a),))
                    for h in range(k): used[h]-=a[h]
                return
            for z in range(max(0,rem-tail[j+1]),min(cap[j],rem,room)+1):
                a[j] = z
                yield from fill(j+1,rem-z,room-z+old[j])
        yield from fill(0,need,L[i-1]-L[i] if i else need)
    yield from walk(0,prev,())

@cache
def c(B,cap=4):
    return sum(1 for _ in islice(tableaux(B),cap))

@cache
def flags(B):
    n = len(B[2])
    l,m,v = original(B,1)
    return n,(l[::-1],m[::-1],tuple(n-z for z in v))

@cache
def arr(B,C):
    n,X = flags(B)
    m,Y = flags(C)
    e = n*m+sum(x*(y-z) for a,d in zip(X,Y) for x,y,z in zip(a,d,d[1:]+(m,)))
    u = int(B==C)-e
    assert u>=0,(B,C,e)
    return u

assert all(c(g,2)==1 and arr(g,g)==0 and c(join(b,g))==3 for g in types)

def elim(A,v):
    assert A[v][v]==0
    ix = [i for i in range(len(A)) if i!=v]
    return [[A[i][j]+A[i][v]*A[v][j] for j in ix] for i in ix]

def quotient(A,d):
    k = len(d)
    if not k: return 0
    G = nx.DiGraph()
    G.add_nodes_from(range(k))
    G.add_edges_from((i,j) for i in range(k) for j in range(k) if A[i][j])
    cc = list(map(sorted,nx.strongly_connected_components(G)))
    if len(cc)>1:
        return sum(quotient([[A[i][j] for j in s] for i in s],[d[i] for i in s]) for s in cc)
    if k==1:
        u = A[0][0]
        return 0 if u==0 else d[0] if u==1 else 1+(u-1)*d[0]**2
    for v in range(k):
        inc = sum(d[i]*A[i][v] for i in range(k))
        out = sum(d[i]*A[v][i] for i in range(k))
        if not A[v][v] and d[v]>=min(inc,out):
            return quotient(elim(A,v),d[:v]+d[v+1:])
    return 1+sum(A[i][j]*d[i]*d[j] for i in range(k) for j in range(k))-sum(z*z for z in d)

def dimensions(s):
    growing = {types[i] for i in bits(s)}
    V = sorted(growing|bm.keys())
    A = [[arr(x,y) for y in V] for x in V]
    d1 = quotient(A,[bm[x]+int(x in growing) for x in V])
    t = 0
    while growing:
        v = next(j for j,y in enumerate(V) if y in growing and
                 all(x not in growing or not A[i][j] for i,x in enumerate(V)))
        x = V[v]
        t = max(t,sum(A[i][v]*bm[y] for i,y in enumerate(V))-bm[x])
        growing.remove(x)
        A = elim(A,v)
        V.pop(v)
    return d1,quotient(A,[bm[x] for x in V]),t

K = len(types)
G = nx.Graph()
G.add_nodes_from(range(K))
for i,j in combinations(range(K),2):
    if c(join(b,types[i],types[j]))==3:
        G.add_edge(i,j)
parents = [sum(1<<i for i in s) for s in nx.find_cliques(G)]
inc = [sum(1<<i for i,x in enumerate(types) if arr(x,y)) for y in types]

@cache
def cyclic(s):
    while s:
        src = sum(1<<i for i in bits(s) if not inc[i]&s)
        if not src: return True
        s ^= src
    return False

def canonical(ms):
    out = []
    for s in sorted(set(ms),key=lambda s:(-s.bit_count(),s)):
        if not any((s&w)==s for w in out):
            out.append(s)
    return tuple(sorted(out))

todo,seen,leaves,bad = parents[:],set(),set(),set()
while todo:
    s = todo.pop()
    if s in seen: continue
    seen.add(s)
    if not cyclic(s):
        leaves.add(s)
        continue
    h = s
    for i in bits(s):
        if cyclic(h^(1<<i)): h ^= 1<<i
    if h not in bad:
        bad.add(h)
        g = join(*(types[i] for i in bits(h)))
        print("minimal cyclic obstruction",g,"c(g),c(b+g)",c(g,20),c(join(b,g),20),flush=True)
        assert c(g,2)==2 and c(join(b,g))==4
    todo.extend(s^(1<<i) for i in bits(h))
maxima = canonical(leaves)
print("survivor types by central rank",dict(Counter(len(g[2]) for g in types)),
      "compatible pairs",G.number_of_edges(),"maximal acyclic support sizes",
      dict(sorted(Counter(s.bit_count() for s in maxima).items())),flush=True)

# Independent offset parameterization: fix one genuine seed tableau, let
# entries vary in Z with all row and letter sums fixed, and keep precisely
# the inequalities on which every generator tableau has zero slack.
@cache
def matrix(n):
    cells = [(i,j) for i in range(n) for j in range(i+1)]
    ix = {p:n+k for k,p in enumerate(cells)}
    I = np.eye(n+len(cells),dtype=np.int64)
    Z = np.zeros(len(I),dtype=np.int64)
    A = list(I)
    for i,j in cells:
        if i:
            A.append(I[i-1]+sum((I[ix[i-1,h]] for h in range(j)),Z)
                     -sum((I[ix[i,h]] for h in range(j+1)),Z))
        if j:
            A.append(sum((I[ix[k,j-1]] for k in range(j-1,i)),Z)
                     -sum((I[ix[k,j]] for k in range(j,i+1)),Z))
    A = np.array(A)
    K = np.zeros((len(I),(n-1)*(n-2)//2),dtype=np.int64)
    col = 0
    for i in range(1,n-1):
        for j in range(i):
            K[ix[i,j],col] = K[ix[n-1,i],col] = 1
            K[ix[i,i],col] = K[ix[n-1,j],col] = -1
            col += 1
    assert col==K.shape[1]
    return A,A@K,cells

def slack(B,M,T):
    L = original(B,M)[0]
    A,_,cells = matrix(len(L))
    w = np.array([x-y for x,y in zip(L,L[1:]+(0,))]+
                 [T[i][j] if j<len(T[i]) else 0 for i,j in cells],dtype=np.int64)
    sl = A@w
    assert min(sl)>=0
    return sl

@cache
def gs(i,M):
    ts = list(islice(tableaux(types[i],M),2))
    assert len(ts)==1
    return slack(types[i],M,ts[0])

@cache
def mask(i,M):
    return sum(1<<j for j in np.flatnonzero(gs(i,M)==0).tolist())

lib = CDLL(find_library("isl"))
ptr = c_void_p
def fn(name,rest,*args):
    f = getattr(lib,"isl_"+name)
    f.restype,f.argtypes = rest,list(args)
    return f
ctx = fn("ctx_alloc",ptr)()
read = fn("set_read_from_str",ptr,ptr,c_char_p)
subset = fn("set_is_subset",c_int,ptr,ptr)
free = fn("set_free",ptr,ptr)
data = {}
for M in (1,2):
    ts = list(tableaux(b,M))
    assert len(ts)=={1:3,2:6}[M]
    w = slack(b,M,ts[0])
    _,AK,_ = matrix(r*M)
    terms = [tuple((i,int(a[i])) for i in np.flatnonzero(a).tolist()) for a in AK]
    data[M] = w,terms,AK.shape[1]

def poly(M,active,shift=None):
    w,terms,k = data[M]
    cuts = {}
    for j in bits(active):
        c = int(w[j])+(0 if shift is None else int(shift[j]))
        a = terms[j]
        if a or c<0:
            cuts[a] = min(c,cuts.get(a,c))
    eq = [str(c)+''.join('%+d*x%d'%(z,i) for i,z in a)+' >= 0' for a,c in cuts.items()]
    text = '{ ['+','.join('x%d'%i for i in range(k))+'] : '+(' and '.join(eq) or '1=1')+' }'
    P = read(ctx,text.encode())
    assert P
    return P

full = {M:(1<<len(data[M][0]))-1 for M in data}
base = {M:poly(M,full[M]) for M in data}
@cache
def contained(M,active):
    P = poly(M,active)
    z = subset(P,base[M])
    free(P)
    assert z>=0
    return bool(z)

def terminal(s,M):
    active = full[M]
    for i in bits(s): active &= mask(i,M)
    return contained(M,active)

def finite(s,M,t):
    shift = t*sum((gs(i,M) for i in bits(s)),np.zeros_like(data[M][0]))
    P = poly(M,full[M],shift)
    z = subset(P,base[M])
    free(P)
    assert z>=0
    return bool(z)

@cache
def union_size(ms):
    if not ms: return 0
    if len(ms)==1: return 1<<ms[0].bit_count()
    common = ms[0]
    for s in ms[1:]: common &= s
    if common:
        return (1<<common.bit_count())*union_size(tuple(s^common for s in ms))
    freq = Counter(i for s in ms for i in bits(s))
    v = 1<<min(freq,key=lambda i:abs(2*freq[i]-len(ms)))
    return (union_size(canonical(s&~v for s in ms))+
            union_size(canonical(s^v for s in ms if s&v)))

hist,thresholds,passed = Counter(),Counter(),[]
for s in sorted(maxima,key=lambda x:(-x.bit_count(),x)):
    d1,de,t0 = dimensions(s)
    h1,h2 = terminal(s,1),terminal(s,2)
    hist[d1,de,3 if h1 else "4+",6 if h2 else "7+"] += 1
    thresholds[t0] += 1
    if de==2 and h1 and h2:
        passed.append(s)
    else:
        print("flagged support",[types[i] for i in bits(s)],"two tests",d1,de,t0,h1,h2,flush=True)
        for t in sorted({1,max(1,t0)}):
            q1,q2 = finite(s,1,t),finite(s,2,t)
            print("actual t",t,"H1=3?",q1,"H2=6?",q2,flush=True)
            if q1 and (not q2 or (d1 if t==1 else de)>=3):
                print("actual conjugated candidate",
                      join(b,*([types[i] for i in bits(s)]*t)),flush=True)
print("maximal support histogram (d1,eventual d,eventual H1,eventual H2)",dict(hist),
      "dimension stabilization bounds",dict(sorted(thresholds.items())),flush=True)
old = sum(1<<i for i,g in enumerate(types) if len(g[2])<=4)
oldcount = union_size(canonical(old&s for s in passed))
total = union_size(canonical(passed))
print("triangular supports including empty:",total,"of",union_size(maxima),
      "; central rank <=4 control:",oldcount,
      "; supports using at least one rank-five type:",total-oldcount,
      "; elapsed",round(monotonic()-start,1),flush=True)
assert oldcount==4810176
for P in base.values(): free(P)
fn("ctx_free",None,ptr)(ctx)
```
