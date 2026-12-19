```python
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p, c_int, string_at
from ctypes.util import find_library
from functools import cache
from itertools import combinations, islice
from time import monotonic
import networkx as nx

start = monotonic()
r = 9

def unpack(s):
    return tuple(() if a == "-" else tuple(map(int, a)) for a in s.split("/"))

types = sorted(map(unpack, """
-/1/1 -/2/2 -/5/5 -/8/8 1/-/1 1/2/3 1/3/4 1/4/5 1/7/8 2/2/4 2/3/5 3/2/5
4/2/51 5/-/5 6/-/6 6/2/71 6/2/8 6/7/85 61/5/75 61/51/85 61/6/85 62/5/85
7/2/81 71/5/85 8/-/8 5/72/851 6/62/851 6/72/861 611/52/852 63/5/851
631/53/855 641/52/855 62/52/8511 63/42/8511 63/522/85311 66311/552/88553
63/752/88511 -/9/9 6/72/951 6/8/95 9/-/9
""".split()))
assert len(set(types)) == 41
bm = Counter(map(unpack, "-/5/5 -/5/5 1/-/1 1/-/1 3/2/5 6/2/8 6/2/8 6/7/85".split()))

def join(*Bs):
    return tuple(tuple(sorted((x for B in Bs for x in B[j]), reverse=True)) for j in range(3))

b = join(*bm.elements())
assert b == unpack("666311/755222/888555511")

def bits(s):
    while s:
        h = s & -s
        yield h.bit_length()-1
        s ^= h

@cache
def rows(B,M=1):
    return tuple(tuple(sum(M*h >= i for h in a) for i in range(1,r*M+1)) for a in B)

def tableaux(B,M=1):
    L,C,N = rows(B,M)
    n = len(N)
    if sum(L)+sum(C)!=sum(N) or any(max(x,y)>z for x,y,z in zip(L,C,N)):
        return
    used = [0]*n
    def walk(i,T):
        if i==n:
            if tuple(used)==C:
                yield T
            return
        need = N[i]-L[i]
        cap = [min(C[j]-used[j],used[j-1]-used[j] if j else need) for j in range(i+1)]
        tail = [0]*(i+2)
        for j in reversed(range(i+1)):
            tail[j] = tail[j+1]+cap[j]
        a = [0]*n
        def fill(j,rem,room):
            if rem>tail[j]:
                return
            if j>i:
                if rem==0:
                    for h in range(i+1): used[h]+=a[h]
                    yield from walk(i+1,T+(tuple(a),))
                    for h in range(i+1): used[h]-=a[h]
                return
            for z in range(max(0,rem-tail[j+1]),min(cap[j],rem,room)+1):
                a[j] = z
                yield from fill(j+1,rem-z,room-z+(T[-1][j] if i else 0))
        yield from fill(0,need,L[i-1]-L[i] if i else need)
    yield from walk(0,())

@cache
def count(B,cap=4):
    return sum(1 for _ in islice(tableaux(B),cap))

@cache
def flags(B):
    n = len(B[2])
    l,m,v = rows(B)
    return n,(l[::-1],m[::-1],tuple(n-z for z in v))

@cache
def arrows(B,C):
    n,X = flags(B)
    m,Y = flags(C)
    e = n*m+sum(x*(y-z) for a,d in zip(X,Y) for x,y,z in zip(a,d,d[1:]+(m,)))
    u = int(B==C)-e
    assert u>=0,(B,C,e)
    return u

assert all(count(g,2)==1 and count(join(b,g))==3 and arrows(g,g)==0 for g in types)

def elim(A,v):
    assert not A[v][v]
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
        loops = A[0][0]
        return 0 if loops==0 else d[0] if loops==1 else 1+(loops-1)*d[0]**2
    for v in range(k):
        inc = sum(d[i]*A[i][v] for i in range(k))
        out = sum(d[i]*A[v][i] for i in range(k))
        if not A[v][v] and d[v]>=min(inc,out):
            return quotient(elim(A,v),d[:v]+d[v+1:])
    return 1+sum(A[i][j]*d[i]*d[j] for i in range(k) for j in range(k))-sum(z*z for z in d)

def dimensions(s):
    growing = {types[i] for i in bits(s)}
    V = sorted(bm.keys() | growing)
    A = [[arrows(x,y) for y in V] for x in V]
    d1 = quotient(A,[bm[x]+int(x in growing) for x in V])
    t0 = 0
    while growing:
        v = next(j for j,y in enumerate(V) if y in growing and
                 all(x not in growing or not A[i][j] for i,x in enumerate(V)))
        x = V[v]
        t0 = max(t0,sum(A[i][v]*bm[y] for i,y in enumerate(V))-bm[x])
        growing.remove(x)
        A = elim(A,v)
        V.pop(v)
    return d1,quotient(A,[bm[x] for x in V]),t0

def canonical(ms):
    out = []
    for s in sorted(set(ms),key=lambda s:(-s.bit_count(),s)):
        if not any((s&w)==s for w in out):
            out.append(s)
    return tuple(sorted(out))

K = len(types)
G = nx.Graph()
G.add_nodes_from(range(K))
for i,j in combinations(range(K),2):
    if count(join(b,types[i],types[j]))==3:
        G.add_edge(i,j)
parents = [sum(1<<i for i in s) for s in nx.find_cliques(G)]
inc = [sum(1<<i for i,x in enumerate(types) if arrows(x,y)) for y in types]

@cache
def cyclic(s):
    while s:
        src = sum(1<<i for i in bits(s) if not inc[i]&s)
        if not src: return True
        s ^= src
    return False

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
        a,c = count(g,20),count(join(b,g),20)
        assert a>=2 and c>=4
        print("cyclic obstruction",g,"generator and translated counts (cap 20)",a,c,flush=True)
    todo.extend(s^(1<<i) for i in bits(h))

maxima = canonical(leaves)
print("rank nine: primitive types",K,"compatible pairs",G.number_of_edges(),
      "maximal acyclic support sizes",dict(sorted(Counter(s.bit_count() for s in maxima).items())),
      flush=True)

# Deviations of S[i,j] = total entries <= j in rows 1,...,i.
# S on the three sides has deviation zero. Each row below has at most
# four nonzero coefficients; no numerical relaxation is used.
@cache
def model(n):
    cells = [(i,j) for i in range(2,n) for j in range(1,i)]
    index = {p:k for k,p in enumerate(cells)}
    spec,lin = [],[]
    def add(gap,*terms):
        a = Counter()
        for z,i,j in terms:
            if (i,j) in index: a[index[i,j]]+=z
        lin.append(tuple(sorted((i,z) for i,z in a.items() if z)))
        spec.append((gap,terms))
    for i in range(1,n+1):
        for j in range(1,i+1):
            add(None,(1,i,j),(-1,i-1,j),(-1,i,j-1),(1,i-1,j-1))
            if i>=2:
                add(i-2,(1,i-1,j-1),(-1,i-2,j-1),(-1,i,j),(1,i-1,j))
            if j>=2:
                add(None,(1,i-1,j-1),(-1,i-1,j-2),(-1,i,j),(1,i,j-1))
    return cells,spec,lin

def cumul(T):
    n = len(T)
    S = [[0]*(n+1) for _ in range(n+1)]
    for i,row in enumerate(T,1):
        h = 0
        for j,z in enumerate(row,1):
            h += z
            S[i][j] = S[i-1][j]+h
    return S

def slack(B,M,T):
    L = rows(B,M)[0]
    S = cumul(T)
    sl = tuple((L[gap]-L[gap+1] if gap is not None else 0)+sum(z*S[i][j] for z,i,j in terms)
               for gap,terms in model(len(L))[1])
    assert min(sl)>=0
    return sl

@cache
def gs(i,M):
    ts = list(islice(tableaux(types[i],M),2))
    assert len(ts)==1
    return slack(types[i],M,ts[0])

@cache
def mask(i,M):
    return sum(1<<j for j,z in enumerate(gs(i,M)) if not z)

seedsl = {}
full = {}
for M in (1,2):
    ts = list(tableaux(b,M))
    assert len(ts)=={1:3,2:6}[M]
    seedsl[M] = slack(b,M,ts[0])
    full[M] = (1<<len(seedsl[M]))-1

lib = CDLL(find_library("isl"))
ptr = c_void_p
def fn(name,rest,*args):
    f = getattr(lib,"isl_"+name)
    f.restype,f.argtypes = rest,list(args)
    return f
ctx = fn("ctx_alloc",ptr)()
read = fn("set_read_from_str",ptr,ptr,c_char_p)
subset = fn("set_is_subset",c_int,ptr,ptr)
copy = fn("set_copy",ptr,ptr)
subtract = fn("set_subtract",ptr,ptr,ptr)
sample = fn("set_sample_point",ptr,ptr)
get = fn("point_get_coordinate_val",ptr,ptr,c_int,c_int)
valstr = fn("val_to_str",ptr,ptr)
valfree = fn("val_free",ptr,ptr)
ptfree = fn("point_free",ptr,ptr)
free = fn("set_free",ptr,ptr)
libc = CDLL(None)
libc.free.argtypes,libc.free.restype = [ptr],None

@cache
def format_lhs(a):
    return ''.join('%+d*x%d'%(z,i) for i,z in a)

def poly(M,active,shift=None):
    cells,_,lin = model(r*M)
    cut = {}
    for j in bits(active):
        a = lin[j]
        c = seedsl[M][j]+(shift[j] if shift else 0)
        if a or c<0:
            cut[a] = min(c,cut.get(a,c))
    eq = [str(c)+format_lhs(a)+' >= 0' for a,c in cut.items()]
    text = '{ ['+','.join('x%d'%i for i in range(len(cells)))+'] : '+(' and '.join(eq) or '1=1')+' }'
    P = read(ctx,text.encode())
    assert P
    return P

baseP = {M:poly(M,full[M]) for M in (1,2)}
proved = {1:[],2:[]}
@cache
def inclusion(M,active):
    if any((w&active)==w for w in proved[M]):
        return True
    P = poly(M,active)
    z = subset(P,baseP[M])
    free(P)
    assert z>=0
    if z:
        proved[M] = [w for w in proved[M] if (w&active)!=active]+[active]
    return bool(z)

def active_mask(s,M):
    active = full[M]
    for i in bits(s): active &= mask(i,M)
    return active

def growth(s,M):
    return tuple(map(sum,zip(*(gs(i,M) for i in bits(s)))))

def extra_threshold(s,M,active):
    P = subtract(poly(M,active),copy(baseP[M]))
    pt = sample(P)
    assert pt
    cells,_,lin = model(r*M)
    w = []
    for i in range(len(cells)):
        v = get(pt,3,i)
        text = valstr(v)
        w.append(int(string_at(text)))
        libc.free(text)
        valfree(v)
    ptfree(pt)
    t = 0
    for a,c,g in zip(lin,seedsl[M],growth(s,M)):
        u = c+sum(z*w[i] for i,z in a)
        if g: t=max(t,-(u//g))
        else: assert u>=0
    return t,tuple(w)

def finite(s,M,t):
    P = poly(M,full[M],[t*g for g in growth(s,M)])
    z = subset(P,baseP[M])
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
    return union_size(canonical(s&~v for s in ms))+union_size(canonical(s^v for s in ms if s&v))

old = sum(1<<i for i,g in enumerate(types) if g[2][0]<=8)
scalar = sum(1<<types.index(unpack(s)) for s in ("-/9/9","9/-/9"))
assert old.bit_count()==37
# The two full-height columns translate an input and the output by a
# determinant at every repeated-row scale. They cannot affect H(M).
assert all((s&scalar)==scalar for s in maxima)
oldcontrol = union_size(canonical(s&old for s in maxima))
print("old-support projection",oldcontrol,"all eligible supports",union_size(maxima),flush=True)
assert oldcontrol==5871040

passed,hist,t_bounds = [],Counter(),Counter()
for s in sorted(maxima,key=lambda x:(-x.bit_count(),x)):
    if monotonic()-start>273:
        print("time budget reached; unchecked maximal supports are not exclusions",flush=True)
        break
    d1,de,t0 = dimensions(s)
    active = {M:active_mask(s,M) for M in (1,2)}
    exact = {M:inclusion(M,active[M]) for M in (1,2)}
    hist[d1,de,3 if exact[1] else "4+",6 if exact[2] else "7+"]+=1
    t_bounds[t0]+=1
    if de==2 and all(exact.values()):
        passed.append(s)
    else:
        test = {1,max(1,t0)}
        print("flagged generators",[types[i] for i in bits(s)],"dimension",d1,de,t0,flush=True)
        for M in (1,2):
            if not exact[M]:
                t,w = extra_threshold(s,M,active[M])
                test.add(max(1,t))
                print("extra scale",M,"sufficient t",t,"cumulative deviations",w,flush=True)
        for t in sorted(test):
            e1,e2 = finite(s,1,t),finite(s,2,t)
            print("actual diagonal t",t,"H1=3?",e1,"H2=6?",e2,flush=True)
            if e1 and (not e2 or (d1 if t==1 else de if t>=t0 else 0)>=3):
                print("candidate conjugated triple",join(b,*([types[i] for i in bits(s)]*t)),flush=True)
    if sum(hist.values())%100==0:
        print("completed",sum(hist.values()),"of",len(maxima),"seconds",round(monotonic()-start,1),flush=True)

total = union_size(canonical(passed))
oldpassed = union_size(canonical(s&old for s in passed))
print("completed",sum(hist.values()),"/",len(maxima),"(d1,eventual d,eventual H1,eventual H2)",dict(hist),
      "largest sufficient dimension threshold",max(t_bounds,default=0),
      "certified supports including empty",total,"of",union_size(maxima),
      "using at least one ninth-row type",total-oldpassed,"elapsed",round(monotonic()-start,1),flush=True)
for P in baseP.values(): free(P)
fn("ctx_free",None,ptr)(ctx)
```
