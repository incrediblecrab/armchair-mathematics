```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations, islice, product
from time import monotonic
import ctypes as ct
from ctypes.util import find_library
import networkx as nx

# Same diagonal test, extending the rank-eight generator pool from Pieri
# to every indecomposable semistable generator of central rank one or two.
start=monotonic()
r=8
b=((6,6,6,3,1,1),(7,5,5,2,2,2),(8,8,8,5,5,5,5,1,1))
bm=Counter({((),(5,),(5,)):2,((1,),(),(1,)):2,((3,),(2,),(5,)):1,
            ((6,),(2,),(8,)):2,((6,),(7,),(8,5)):1})

def part(*xs):
    return tuple(x for x in xs if x)

def plus(*Bs):
    return tuple(tuple(sorted((h for B in Bs for h in B[k]),reverse=True)) for k in range(3))

assert plus(*bm.elements())==b

def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s-=v

def rows(a,n):
    return tuple(sum(h>=i for h in a) for i in range(1,n+1))

def repeat(B,M):
    return tuple(tuple(M*h for h in a) for a in B)

def tableaux(B,n):
    L,C,N=(rows(a,n) for a in B)
    assert sum(C)==sum(N)-sum(L)
    C=part(*C)
    m=len(C)
    def walk(i,u,prev,T):
        if i==n:
            if u==C:
                yield T
            return
        need=N[i]-L[i]
        k=min(m,i+1)
        caps=[min(C[j]-u[j],u[j-1]-u[j] if j else need) for j in range(k)]
        tail=[0]*(k+1)
        for j in reversed(range(k)):
            tail[j]=tail[j+1]+caps[j]
        def fill(j,rem,room,a):
            if rem>tail[j]:
                return
            if j==k:
                if rem==0:
                    v=a+(0,)*(m-k)
                    yield from walk(i+1,tuple(x+y for x,y in zip(u,v)),v,T+(v,))
                return
            for z in range(max(0,rem-tail[j+1]),min(room,rem,caps[j])+1):
                yield from fill(j+1,rem-z,room-z+prev[j],a+(z,))
        yield from fill(0,need,L[i-1]-L[i] if i else need,())
    yield from walk(0,(0,)*m,(0,)*m,())

@cache
def c(B,cap=4):
    return sum(1 for _ in islice(tableaux(B,r),cap))

pool=set()
for p,q in product(range(r+1),repeat=2):
    if 0<p+q<=r:
        pool.add((part(p),part(q),(p+q,)))
# GL2 Clebsch-Gordan: strip the two input determinants s,t. With
# residual row lengths x+j,y+j, only 0<j<min(x+j,y+j) is indecomposable.
for x,y,j in product(range(1,r+1),repeat=3):
    room=r-x-y-j
    for s in range(room+1):
        for t in range(room-s+1):
            pool.add((part(s+x+j,s),part(t+y+j,t),(s+t+x+y+j,s+t+j)))
types=sorted(g for g in pool if c(plus(b,g))==3)
print("pool, singles preserving three, by central rank:",
      dict(Counter(len(g[2]) for g in pool)),dict(Counter(len(g[2]) for g in types)),flush=True)

@cache
def flags(B):
    n=len(B[2])
    l,m,v=(rows(a,r) for a in B)
    return n,(l[::-1],m[::-1],tuple(n-z for z in v))

@cache
def arrows(B,C):
    n,X=flags(B)
    m,Y=flags(C)
    e=n*m+sum(x*(y-z) for a,d in zip(X,Y) for x,y,z in zip(a,d,d[1:]+(m,)))
    u=int(B==C)-e
    assert u>=0,(B,C,e)
    return u

assert all(arrows(g,g)==0 for g in types)
G=nx.Graph()
G.add_nodes_from(range(len(types)))
for i,j in combinations(range(len(types)),2):
    if c(plus(b,types[i],types[j]))==3:
        G.add_edge(i,j)
parents=[sum(1<<i for i in s) for s in nx.find_cliques(G)]
print("pair-compatible pairs",G.number_of_edges(),"maximal clique sizes",
      dict(Counter(s.bit_count() for s in parents)),flush=True)

inc=[sum(1<<i for i,x in enumerate(types) if arrows(x,y)) for y in types]
@cache
def cyclic(s):
    while s:
        src=sum(1<<i for i in bits(s) if not inc[i]&s)
        if not src:
            return True
        s^=src
    return False

todo=parents[:]
seen,leaves,bad=set(),set(),set()
while todo:
    s=todo.pop()
    if s in seen:
        continue
    seen.add(s)
    if not cyclic(s):
        leaves.add(s)
        continue
    h=s
    for i in bits(s):
        if cyclic(h^(1<<i)):
            h^=1<<i
    if h not in bad:
        bad.add(h)
        g=plus(*(types[i] for i in bits(h)))
        assert c(g,2)==2 and c(plus(b,g))==4
    todo.extend(s^(1<<i) for i in bits(h))
maxima=sorted((s for s in leaves if not any(s!=t and s&t==s for t in leaves)),
              key=lambda s:(-s.bit_count(),s))
print("minimal cycle obstructions encountered, by size:",dict(Counter(s.bit_count() for s in bad)),
      "acyclic maximal sizes:",dict(Counter(s.bit_count() for s in maxima)),flush=True)

def eliminate(A,v):
    assert not A[v][v]
    ix=[i for i in range(len(A)) if i!=v]
    return [[A[i][j]+A[i][v]*A[v][j] for j in ix] for i in ix]

def quotient(A,d):
    k=len(d)
    if k==0:
        return 0
    graph=nx.DiGraph()
    graph.add_nodes_from(range(k))
    graph.add_edges_from((i,j) for i,j in product(range(k),repeat=2) if A[i][j])
    cc=list(map(sorted,nx.strongly_connected_components(graph)))
    if len(cc)>1:
        return sum(quotient([[A[i][j] for j in s] for i in s],[d[i] for i in s]) for s in cc)
    if k==1:
        z=A[0][0]
        return 0 if not z else d[0] if z==1 else 1+(z-1)*d[0]**2
    for v in range(k):
        incv=sum(d[i]*A[i][v] for i in range(k))
        outv=sum(d[i]*A[v][i] for i in range(k))
        if not A[v][v] and d[v]>=min(incv,outv):
            return quotient(eliminate(A,v),d[:v]+d[v+1:])
    return 1+sum(A[i][j]*d[i]*d[j] for i,j in product(range(k),repeat=2))-sum(z*z for z in d)

@cache
def dims(s):
    growing={types[i] for i in bits(s)}
    W=sorted(bm.keys() | growing)
    A=[[arrows(x,y) for y in W] for x in W]
    at1=quotient(A,[bm[x]+int(x in growing) for x in W])
    t=0
    while growing:
        v=next(j for j,y in enumerate(W) if y in growing and
               all(not A[i][j] or x not in growing for i,x in enumerate(W)))
        x=W[v]
        t=max(t,sum(A[i][v]*bm[y] for i,y in enumerate(W))-bm[x])
        growing.remove(x)
        A=eliminate(A,v)
        W.pop(v)
    return at1,quotient(A,[bm[x] for x in W]),t

dh=Counter(dims(s)[:2] for s in maxima)
print("maximal dimensions (at 1,eventual)",dict(dh),"seconds",round(monotonic()-start,1),flush=True)

# For fixed scale M the offset polyhedron for a support is obtained by
# intersecting the tight masks of its generator tableaux. Its constants
# are those of the seed, independent of the number or type of generators.
def model(B,n,T=None):
    L,C,N=(rows(a,n) for a in B)
    rb=[0]+list(accumulate(v-l for v,l in zip(N,L)))
    cb=[0]+list(accumulate(C))
    k=0
    S={}
    for i,j in product(range(n+1),repeat=2):
        v,z=-1,0
        if i and j:
            if i==n:
                z=cb[j]
            elif j>=i:
                z=rb[i]
            else:
                v,k=k,k+1
        S[i,j]=v,z
    coeffs=[]
    def add(c,*terms):
        coeff=Counter()
        for z,i,j in terms:
            v,w=S[i,j]
            c+=z*w
            if v>=0:
                coeff[v]+=z
        coeffs.append((tuple(sorted((i,z) for i,z in coeff.items() if z)),c))
    for i,j in product(range(1,n+1),repeat=2):
        if j<=i:
            add(0,(1,i,j),(-1,i-1,j),(-1,i,j-1),(1,i-1,j-1))
        if i>=2:
            add(L[i-2]-L[i-1],(1,i-1,j-1),(-1,i-2,j-1),(-1,i,j),(1,i-1,j))
        if j>=2:
            add(0,(1,i-1,j-1),(-1,i-1,j-2),(-1,i,j),(1,i,j-1))
    if T is None:
        return k,coeffs
    w=[0]*k
    byletter=[0]*n
    for i,row in enumerate(T,1):
        for j,z in enumerate(row):
            byletter[j]+=z
        for j,z in enumerate(accumulate(byletter),1):
            v,c0=S[i,j]
            if v>=0:
                w[v]=z
            else:
                assert z==c0
    return tuple(c+sum(z*w[i] for i,z in a) for a,c in coeffs)

@cache
def generatorslack(idx,M):
    B=repeat(types[idx],M)
    Ts=list(islice(tableaux(B,r*M),2))
    assert len(Ts)==1
    sl=model(B,r*M,Ts[0])
    assert min(sl)>=0
    return sl

@cache
def base(M):
    return model(repeat(b,M),r*M)

lib=ct.CDLL(find_library("isl"))
ptr=ct.c_void_p
def fn(name,rest,*args):
    f=getattr(lib,"isl_"+name)
    f.restype,f.argtypes=rest,list(args)
    return f
ctx=fn("ctx_alloc",ptr)()
read=fn("set_read_from_str",ptr,ptr,ct.c_char_p)
detect=fn("set_detect_equalities",ptr,ptr)
copy=fn("set_copy",ptr,ptr)
sample=fn("set_sample_point",ptr,ptr)
empty=fn("set_is_empty",ct.c_int,ptr)
single=fn("set_from_point",ptr,ptr)
sub=fn("set_subtract",ptr,ptr,ptr)
free=fn("set_free",ptr,ptr)

@cache
def lattice_count(k,ineq):
    text=('{ ['+','.join('x%d'%i for i in range(k))+'] : '+
          ' and '.join(str(c)+''.join('%+d*x%d'%(z,v) for v,z in a)+' >= 0' for a,c in ineq)+' }')
    P=read(ctx,text.encode())
    assert P
    P=detect(P)
    res=0
    while res<7:
        done=empty(P)
        assert done>=0
        if done:
            break
        pt=sample(copy(P))
        assert pt
        P=sub(P,single(pt))
        assert P
        res+=1
    free(P)
    return res

def test_count(s,M,t=None):
    k,baseineq=base(M)
    slacks=[generatorslack(i,M) for i in bits(s)]
    tight={}
    for j,(a,c) in enumerate(baseineq):
        g=sum(z[j] for z in slacks)
        if t is None and g:
            continue
        w=c+(t or 0)*g
        if a or w<0:
            tight[a]=min(w,tight.get(a,w))
    return lattice_count(k,tuple(sorted(tight.items())))

assert (test_count(0,1),test_count(0,2))==(3,6)
classified=[]
unresolved=[]
hist=Counter()
for s in maxima:
    if monotonic()-start>270:
        break
    d1,de,t0=dims(s)
    h2=test_count(s,2)
    hist[d1,de,h2]+=1
    if de==2 and h2==6:
        classified.append(s)
    else:
        z1,z2=test_count(s,1,1),test_count(s,2,1)
        unresolved.append((s,de,h2,z1,z2))
        print("flagged",hex(s),"d1,d∞,t0,H2∞; H1,H2 at t=1",d1,de,t0,h2,z1,z2,
              "gens",[types[i] for i in bits(s)],flush=True)
        if z1==3 and (d1>=3 or z2>=7):
            print("actual candidate conjugate triple",plus(b,*(types[i] for i in bits(s))),flush=True)
            break

def union_size(masks):
    coeff=Counter()
    for s in masks:
        delta=Counter({s:1})
        for t,c in coeff.items():
            delta[s&t]-=c
        coeff.update(delta)
        coeff=Counter({t:c for t,c in coeff.items() if c})
    return sum(c*(1<<s.bit_count()) for s,c in coeff.items())

print("finished",sum(hist.values()),"of",len(maxima),"hist (d1,d∞,eventual H2 capped at 7)",dict(hist),
      "triangular supports including empty:",union_size(classified),"out of",union_size(maxima),
      "seconds",round(monotonic()-start,1),flush=True)
print("mask order for independent reconstruction:",types,flush=True)
fn("ctx_free",None,ptr)(ctx)
```
