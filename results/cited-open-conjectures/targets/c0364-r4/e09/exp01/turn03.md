```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, combinations, islice, product
from time import monotonic
import ctypes as ct
from ctypes.util import find_library
import multiprocessing as mp
import networkx as nx

start = monotonic()
seeds = {
    7: ((5,3,3,1),(5,3,2,1),(9,4,4,3,3)),
    8: ((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3)),
}

def columns(a):
    return tuple(sum(x >= j for x in a) for j in range(1,max(a,default=0)+1))

def rows(a,r):
    return tuple(sum(h > i for h in a) for i in range(r))

def plus(*Bs):
    return tuple(tuple(sorted((h for B in Bs for h in B[k]),reverse=True)) for k in range(3))

@cache
def gen(tag):
    p,q,j = tag
    return tuple(tuple(x for x in a if x) for a in ((p,),(q,),(p+q-j,j)))

def repeat(B,M):
    return tuple(tuple(M*h for h in a) for a in B)

@cache
def count(B,cap=4):
    r = max((h for a in B for h in a),default=0)
    L,C,N = (rows(a,r) for a in B)
    if sum(L)+sum(C)!=sum(N) or any(x>y for x,y in zip(L,N)):
        return 0
    C = tuple(x for x in C if x)
    m = len(C)
    def walk(i,used,prev):
        if i==r:
            if used==C:
                yield 1
            return
        need = N[i]-L[i]
        k = min(i+1,m)
        caps = [min(C[j]-used[j],used[j-1]-used[j] if j else need) for j in range(k)]
        tail = [0]*(k+1)
        for j in reversed(range(k)):
            tail[j] = tail[j+1]+caps[j]
        def fill(j,rem,room,a):
            if rem>tail[j]:
                return
            if j==k:
                if rem==0:
                    v = a+(0,)*(m-k)
                    yield from walk(i+1,tuple(x+y for x,y in zip(used,v)),v)
                return
            for x in range(max(0,rem-tail[j+1]),min(rem,caps[j],room)+1):
                yield from fill(j+1,rem-x,room-x+prev[j],a+(x,))
        yield from fill(0,need,L[i-1]-L[i] if i else need,())
    return sum(islice(walk(0,(0,)*m,(0,)*m),cap))

@cache
def splits(a):
    s = sorted(Counter(a).items(),reverse=True)
    return tuple((tuple(h for (h,m),i in zip(s,ix) for _ in range(i)),
                  tuple(h for (h,m),i in zip(s,ix) for _ in range(m-i)))
                 for ix in product(*(range(m+1) for h,m in s)))

@cache
def factors(B):
    n = len(B[2])
    if not n:
        assert B==((),(),())
        return ()
    for v,w in sorted(splits(B[2]),key=lambda vw:len(vw[0])):
        if not 0<len(v)<=n//2:
            continue
        for a,b in splits(B[0]):
            if len(a)>len(v) or len(b)>len(w):
                continue
            for c,d in splits(B[1]):
                if len(c)>len(v) or len(d)>len(w) or sum(a)+sum(c)!=sum(v):
                    continue
                X,Y=(a,c,v),(b,d,w)
                if count(X,1) and count(Y,1):
                    return factors(X)+factors(Y)
    return (B,)

@cache
def flags(B,r):
    n=len(B[2])
    l,m,v=(rows(a,r) for a in B)
    return n,(l[::-1],m[::-1],tuple(n-z for z in v))

@cache
def arrows(X,Y,r):
    n,aa=flags(X,r)
    m,bb=flags(Y,r)
    e=n*m+sum(x*(y-z) for a,b in zip(aa,bb) for x,y,z in zip(a,b,b[1:]+(m,)))
    u=int(X==Y)-e
    assert u>=0,(X,Y,e)
    return u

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

def dimensions(b,tags,r):
    m,h=Counter(factors(b)),Counter(x for s in tags for x in factors(gen(s)))
    V=sorted(m.keys() | h.keys())
    A=[[arrows(x,y,r) for y in V] for x in V]
    d1=quotient(A,[m[x]+h[x] for x in V])
    t=0
    while any(h[x] for x in V):
        v=next((j for j,y in enumerate(V) if h[y] and
                all(not h[x] or not A[i][j] for i,x in enumerate(V))),None)
        if v is None:
            return d1,None,None
        inc=sum(A[i][v]*m[x] for i,x in enumerate(V))
        x=V[v]
        t=max(t,-((m[x]-inc)//h[x]))
        A=eliminate(A,v)
        V.pop(v)
    return d1,quotient(A,[m[x] for x in V]),t

def maximal(b,r):
    tags=[(p,q,j) for p,q in product(range(r+1),repeat=2) if p or q
          for j in range(max(0,p+q-r),min(p,q)+1) if count(plus(b,gen((p,q,j))))==3]
    G=nx.Graph()
    G.add_nodes_from(range(len(tags)))
    missing=[]
    for i,j in combinations(range(len(tags)),2):
        if count(plus(b,gen(tags[i]),gen(tags[j])))==3:
            G.add_edge(i,j)
        else:
            missing.append((i,j))
    print("rank",r,"single tags in mask order",tags,"incompatible pairs",missing,flush=True)
    return tags,sorted((tuple(sorted(s)) for s in nx.find_cliques(G)),key=lambda s:(-len(s),s))

def offset_system(b,r,tags,M):
    n=r*M
    L,C,N=(rows(a,n) for a in repeat(b,M))
    rb=[0]+list(accumulate(v-l for v,l in zip(N,L)))
    cb=[0]+list(accumulate(C))
    U=[[0]*(n+1) for _ in range(n+1)]
    Lg=[0]*(n+1)
    for p,q,j in tags:
        p,q,j=M*p,M*q,M*j
        for i in range(1,p+1):
            Lg[i]+=1
        for h in range(1,q+1):
            U[h if h<=j else p+h-j][h]+=1
    G=[[0]*(n+1) for _ in range(n+1)]
    for i in range(1,n+1):
        a=0
        for j in range(1,n+1):
            a+=U[i][j]
            G[i][j]=G[i-1][j]+a
    S={}
    k=0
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
    system=[]
    def add(c,g,terms):
        coeff=Counter()
        for sign,i,j in terms:
            v,b0,u=S[i,j]
            c+=sign*b0
            g+=sign*u
            if v>=0:
                coeff[v]+=sign
        assert g>=0,(g,terms)
        a=tuple(sorted((v,z) for v,z in coeff.items() if z))
        if a or c<0:
            system.append((a,c,g))
    for i,j in product(range(1,n+1),repeat=2):
        if j<=i:
            add(0,0,[(1,i,j),(-1,i-1,j),(-1,i,j-1),(1,i-1,j-1)])
        if i>=2:
            add(L[i-2]-L[i-1],Lg[i-1]-Lg[i],
                [(1,i-1,j-1),(-1,i-2,j-1),(-1,i,j),(1,i-1,j)])
        if j>=2:
            add(0,0,[(1,i-1,j-1),(-1,i-1,j-2),(-1,i,j),(1,i,j-1)])
    tight={}
    for a,c,g in system:
        if not g:
            tight[a]=min(c,tight.get(a,c))
    eqs=[str(c)+''.join('%+d*x%d'%(z,v) for v,z in a)+' >= 0' for a,c in sorted(tight.items())]
    text='{ ['+','.join('x%d'%i for i in range(k))+'] : '+(' and '.join(eqs) or '1=1')+' }'
    return k,system,text

islpath=find_library("isl")
print("exact ISL library:",islpath,flush=True)

def enumerate_points(k,text,cap=7):
    lib=ct.CDLL(islpath)
    libc=ct.CDLL(None)
    ptr=ct.c_void_p
    libc.free.argtypes=[ptr]
    libc.free.restype=None
    def fn(name,rest,*args):
        f=getattr(lib,"isl_"+name)
        f.restype,f.argtypes=rest,list(args)
        return f
    ctx=fn("ctx_alloc",ptr)()
    s=fn("set_read_from_str",ptr,ptr,ct.c_char_p)(ctx,text.encode())
    assert s
    s=fn("set_detect_equalities",ptr,ptr)(s)
    assert s
    bounded=fn("set_is_bounded",ct.c_int,ptr)(s)
    assert bounded>=0
    # Even for unbounded sets, extract seven witnesses by sampling and subtraction.
    cp=fn("set_copy",ptr,ptr)
    sample=fn("set_sample_point",ptr,ptr)
    empty=fn("set_is_empty",ct.c_int,ptr)
    singleton=fn("set_from_point",ptr,ptr)
    sub=fn("set_subtract",ptr,ptr,ptr)
    get=fn("point_get_coordinate_val",ptr,ptr,ct.c_int,ct.c_int)
    valstr=fn("val_to_str",ptr,ptr)
    valfree=fn("val_free",ptr,ptr)
    points=[]
    while len(points)<cap:
        exhausted=empty(s)
        assert exhausted>=0
        if exhausted:
            break
        pt=sample(cp(s))
        assert pt
        v=[]
        for i in range(k):
            val=get(pt,3,i)
            t=valstr(val)
            v.append(int(ct.string_at(t)))
            libc.free(t)
            valfree(val)
        points.append(tuple(v))
        s=sub(s,singleton(pt))
        assert s
    fn("set_free",ptr,ptr)(s)
    fn("ctx_free",None,ptr)(ctx)
    assert len(set(points))==len(points)
    return bounded,points

def worker(conn,k,text):
    import traceback
    try:
        conn.send(("OK",enumerate_points(k,text)))
    except Exception:
        conn.send(("ERROR",traceback.format_exc()))
    finally:
        conn.close()

def thresholds(points,system):
    ans=[]
    for v in points:
        t=0
        for a,c,g in system:
            slack=c+sum(z*v[i] for i,z in a)
            if g:
                t=max(t,-(slack//g))
            else:
                assert slack>=0
        ans.append(t)
    return sorted(ans)

jobs=defaultdict(list)
def schedule(key,b,r,tags,M):
    k,system,text=offset_system(b,r,tags,M)
    jobs[k,text].append((key,M,system))

b7=tuple(map(columns,seeds[7]))
for M in (1,2):
    schedule(("logged-342-665",),b7,7,((3,4,2),(6,6,5)),M)

for r,seed in seeds.items():
    b=tuple(map(columns,seed))
    print("rank",r,"conjugate seed H1,H2 (cap 7)",count(b,7),count(repeat(b,2),7),flush=True)
    tags,cliques=maximal(b,r)
    ds=Counter()
    for ix in cliques:
        ts=tuple(tags[i] for i in ix)
        mask=hex(sum(1<<i for i in ix))
        dim=dimensions(b,ts,r)
        ds[dim]+=1
        print("maximal",r,mask,"size",len(ts),"d1,d∞,sufficient t",dim,flush=True)
        for M in (2,1):
            schedule((r,mask),b,r,ts,M)
    print("rank",r,"dimension histogram",dict(ds),flush=True)

print("distinct tight systems",len(jobs),flush=True)
def priority(item):
    labels=[(x[0],x[1]) for x in item[1]]
    if any(k[0]=="logged-342-665" for k,m in labels):
        return 0
    return 1 if labels[0][1]==2 else 2

if islpath:
    ctx=mp.get_context("fork")
    for (k,text),group in sorted(jobs.items(),key=priority):
        remaining=283-(monotonic()-start)
        if remaining<2:
            print("time budget reached",flush=True)
            break
        rx,tx=ctx.Pipe(False)
        proc=ctx.Process(target=worker,args=(tx,k,text))
        proc.start()
        tx.close()
        labels=[(key,M) for key,M,_ in group]
        if rx.poll(min(24,remaining)):
            try:
                status,answer=rx.recv()
            except EOFError:
                status,answer="worker exited",proc.exitcode
            if status=="OK":
                bounded,points=answer
                for key,M,system in group:
                    th=thresholds(points,system)
                    print(key,"M",M,"bounded",bounded,"eventual count",
                          len(points) if len(points)<7 else "7+","witness thresholds",th,flush=True)
                    if key[0]=="logged-342-665":
                        assert len(points)=={1:3,2:6}[M]
                    if len(points)==7:
                        print("seven offsets, row-major S[i,j], 1<=j<i<n:",points,flush=True)
            else:
                print(labels,status,answer,flush=True)
        else:
            print(labels,"timeout, not an exclusion",flush=True)
            proc.terminate()
        proc.join()
        rx.close()
```
