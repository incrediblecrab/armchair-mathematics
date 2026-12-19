```python
from collections import Counter
from functools import cache
from itertools import accumulate, product
import ctypes as ct
from ctypes.util import find_library
import networkx as nx

# Refine the two apparent rank-eight hits before using either as evidence:
# a cyclic generator subfamily may already violate the base-three premise.
tags = tuple(tuple(map(int,s)) for s in """
010 020 050 080 100 111 120 121 130 140 151 170 181 220 230 320 421
500 511 522 555 585 600 611 620 621 622 655 675 686 721 800 811 822 855 888
""".split())
parents = (0xffefff7ff,0xffffff3ff,0xfd000ffff,0xfd100fbff)
assert len(tags)==36
r=8
b=((6,6,6,3,1,1),(7,5,5,2,2,2),(8,8,8,5,5,5,5,1,1))

def bits(s):
    while s:
        v=s & -s
        yield v.bit_length()-1
        s-=v

def rows(a,n):
    return tuple(sum(h>=i for h in a) for i in range(1,n+1))

def gen(t):
    p,q,j=t
    return tuple(tuple(h for h in a if h) for a in ((p,),(q,),(p+q-j,j)))

def plus(*Bs):
    return tuple(tuple(sorted((h for B in Bs for h in B[k]),reverse=True)) for k in range(3))

def gf(t):
    p,q,j=t
    if j and j==min(p,q):
        return (gen((p,0,0)),gen((0,q,0)))
    return (gen(t),)

bm=Counter({
    ((),(5,),(5,)):2, ((1,),(),(1,)):2, ((3,),(2,),(5,)):1,
    ((6,),(2,),(8,)):2, ((6,),(7,),(8,5)):1,
})
assert plus(*bm.elements())==b
fs=[gf(t) for t in tags]
assert all(plus(*f)==gen(t) for t,f in zip(tags,fs))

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
    assert u>=0
    return u

V=sorted(set(bm).union(*(set(f) for f in fs)))
full=nx.DiGraph()
full.add_nodes_from(V)
full.add_edges_from((x,y) for x,y in product(V,repeat=2) if arrows(x,y))

@cache
def cyclic(mask):
    support={x for i in bits(mask) for x in fs[i]}
    return not nx.is_directed_acyclic_graph(full.subgraph(support))

def exact_LR(B):
    n=max(h for a in B for h in a)
    L,C,N=(rows(a,n) for a in B)
    C=tuple(x for x in C if x)
    m=len(C)
    assert sum(C)==sum(N)-sum(L)
    @cache
    def walk(i,u,prev):
        if i==n:
            return int(u==C)
        need=N[i]-L[i]
        k=min(m,i+1)
        caps=[min(C[j]-u[j],u[j-1]-u[j] if j else need) for j in range(k)]
        tail=[0]*(k+1)
        for j in reversed(range(k)):
            tail[j]=tail[j+1]+caps[j]
        def fill(j,rem,room,a):
            if rem>tail[j]:
                return 0
            if j==k:
                if rem:
                    return 0
                a=a+(0,)*(m-k)
                return walk(i+1,tuple(x+y for x,y in zip(u,a)),a)
            return sum(fill(j+1,rem-x,room-x+prev[j],a+(x,))
                       for x in range(max(0,rem-tail[j+1]),min(rem,room,caps[j])+1))
        return fill(0,need,L[i-1]-L[i] if i else need,())
    return walk(0,(0,)*m,(0,)*m)

todo=list(parents)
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
        if cyclic(h ^ (1<<i)):
            h ^= 1<<i
    if h not in bad:
        bad.add(h)
        ts=[tags[i] for i in bits(h)]
        g=plus(*(gen(t) for t in ts))
        cg,cbg=exact_LR(g),exact_LR(plus(b,g))
        print("minimal cyclic obstruction",ts,"conjugate generator triple",g,
              "exact c(g), c(b+g)",cg,cbg,flush=True)
        assert cg>=2 and cbg>=4
    todo.extend(s ^ (1<<i) for i in bits(h))

maxima=sorted((s for s in leaves if not any(s!=t and s&t==s for t in leaves)),
              key=lambda s:(-s.bit_count(),s))

def union_count(maxima):
    # Inclusion-exclusion over downsets; intersections are bitwise AND.
    coeff=Counter()
    for s in maxima:
        delta=Counter({s:1})
        for t,c in coeff.items():
            delta[s&t]-=c
        coeff.update(delta)
        coeff=Counter({t:c for t,c in coeff.items() if c})
    return sum(c*(1<<s.bit_count()) for s,c in coeff.items())

print("pair-compatible supports including empty:",union_count(parents),
      "after independently verified obstructions:",union_count(maxima),flush=True)
print("remaining maximal masks",[(hex(s),s.bit_count()) for s in maxima],flush=True)

def eliminate(A,v):
    assert not A[v][v]
    ix=[i for i in range(len(A)) if i!=v]
    return [[A[i][j]+A[i][v]*A[v][j] for j in ix] for i in ix]

def quotient(A,d):
    k=len(d)
    if not k:
        return 0
    G=nx.DiGraph()
    G.add_nodes_from(range(k))
    G.add_edges_from((i,j) for i,j in product(range(k),repeat=2) if A[i][j])
    cc=list(map(sorted,nx.strongly_connected_components(G)))
    if len(cc)>1:
        return sum(quotient([[A[i][j] for j in s] for i in s],[d[i] for i in s]) for s in cc)
    if k==1:
        u=A[0][0]
        return 0 if not u else d[0] if u==1 else 1+(u-1)*d[0]**2
    for v in range(k):
        inc=sum(d[i]*A[i][v] for i in range(k))
        out=sum(d[i]*A[v][i] for i in range(k))
        if not A[v][v] and d[v]>=min(inc,out):
            return quotient(eliminate(A,v),d[:v]+d[v+1:])
    return 1+sum(A[i][j]*d[i]*d[j] for i,j in product(range(k),repeat=2))-sum(x*x for x in d)

def dimensions(s):
    h=Counter(x for i in bits(s) for x in fs[i])
    W=sorted(bm.keys() | h.keys())
    A=[[arrows(x,y) for y in W] for x in W]
    d1=quotient(A,[bm[x]+h[x] for x in W])
    t=0
    while any(h[x] for x in W):
        v=next(j for j,y in enumerate(W) if h[y] and
               all(not h[x] or not A[i][j] for i,x in enumerate(W)))
        x=W[v]
        inc=sum(A[i][v]*bm[y] for i,y in enumerate(W))
        t=max(t,-((bm[x]-inc)//h[x]))
        A=eliminate(A,v)
        W.pop(v)
    return d1,quotient(A,[bm[x] for x in W]),t

def inequalities(s,M):
    n=r*M
    L,C,N=(rows(tuple(M*h for h in a),n) for a in b)
    rb=[0]+list(accumulate(v-l for v,l in zip(N,L)))
    cb=[0]+list(accumulate(C))
    lg=[0]*(n+1)
    U=[[0]*(n+1) for _ in range(n+1)]
    for idx in bits(s):
        p,q,j=(M*h for h in tags[idx])
        for i in range(1,p+1):
            lg[i]+=1
        for h in range(1,q+1):
            U[h if h<=j else p+h-j][h]+=1
    G=[[0]*(n+1) for _ in range(n+1)]
    for i in range(1,n+1):
        for j,z in enumerate(accumulate(U[i])):
            G[i][j]=G[i-1][j]+z
    k=0
    S={}
    for i,j in product(range(n+1),repeat=2):
        v,c=-1,0
        if i and j:
            if i==n:
                c=cb[j]
            elif j>=i:
                c=rb[i]
            else:
                v,k=k,k+1
        S[i,j]=v,c,G[i][j]
    result=[]
    def add(c,g,*terms):
        coeff=Counter()
        for z,i,j in terms:
            v,w,u=S[i,j]
            c+=z*w
            g+=z*u
            if v>=0:
                coeff[v]+=z
        assert g>=0
        a=tuple(sorted((v,z) for v,z in coeff.items() if z))
        if a or c<0:
            result.append((a,c,g))
    for i,j in product(range(1,n+1),repeat=2):
        if j<=i:
            add(0,0,(1,i,j),(-1,i-1,j),(-1,i,j-1),(1,i-1,j-1))
        if i>=2:
            add(L[i-2]-L[i-1],lg[i-1]-lg[i],(1,i-1,j-1),(-1,i-2,j-1),(-1,i,j),(1,i-1,j))
        if j>=2:
            add(0,0,(1,i-1,j-1),(-1,i-1,j-2),(-1,i,j),(1,i,j-1))
    return k,result

lib=ct.CDLL(find_library("isl"))
libc=ct.CDLL(None)
ptr=ct.c_void_p
libc.free.argtypes=[ptr]
libc.free.restype=None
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
singleton=fn("set_from_point",ptr,ptr)
sub=fn("set_subtract",ptr,ptr,ptr)
get=fn("point_get_coordinate_val",ptr,ptr,ct.c_int,ct.c_int)
valstr=fn("val_to_str",ptr,ptr)
valfree=fn("val_free",ptr,ptr)
setfree=fn("set_free",ptr,ptr)

@cache
def points(k,ineq):
    text=('{ ['+','.join('x%d'%i for i in range(k))+'] : '+
          ' and '.join(str(c)+''.join('%+d*x%d'%(z,v) for v,z in a)+' >= 0' for a,c in ineq)+' }')
    s=read(ctx,text.encode())
    assert s
    s=detect(s)
    pts=[]
    while len(pts)<7:
        done=empty(s)
        assert done>=0
        if done:
            break
        pt=sample(copy(s))
        assert pt
        v=[]
        for i in range(k):
            val=get(pt,3,i)
            st=valstr(val)
            v.append(int(ct.string_at(st)))
            libc.free(st)
            valfree(val)
        pts.append(tuple(v))
        s=sub(s,singleton(pt))
        assert s
    setfree(s)
    return tuple(pts)

def solve(system,t=None):
    k,ineq=system
    cutoff={}
    for a,c,g in ineq:
        if t is None and g:
            continue
        w=c+(t or 0)*g
        cutoff[a]=min(w,cutoff.get(a,w))
    pts=points(k,tuple(sorted(cutoff.items())))
    ts=[]
    for p in pts:
        lb=0
        for a,c,g in ineq:
            z=c+sum(z*p[i] for i,z in a)
            if g:
                lb=max(lb,-(z//g))
            else:
                assert z>=0
        ts.append(lb)
    return len(pts),tuple(sorted(ts))

classified=[]
for s in maxima:
    dim=dimensions(s)
    sys1,sys2=(inequalities(s,M) for M in (1,2))
    h1,h2=solve(sys1),solve(sys2)
    print(hex(s),"dimension at 1,eventual,threshold:",dim,
          "eventual H1,H2 (cap 7) with thresholds:",h1,h2,flush=True)
    if dim[1]==2 and h1[0]==3 and h2[0]==6:
        classified.append(s)
    else:
        test={1,max(1,dim[2]),max(1,max(h2[1]))}
        for t in sorted(test):
            print("actual diagonal",hex(s),t,"H1,H2 (cap 7)",
                  solve(sys1,t)[0],solve(sys2,t)[0],flush=True)

print("supports with cutoff-free triangular certificate, including empty:",
      union_count(classified),"out of",union_count(maxima),flush=True)
fn("ctx_free",None,ptr)(ctx)
```
