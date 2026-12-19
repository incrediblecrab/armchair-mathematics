```python
from tempfile import NamedTemporaryFile
from time import monotonic
started = monotonic()

source = r'''
exec(open("/tmp/ktt_diagonal_2og09oxk.py").read())
from itertools import accumulate, combinations
from ctypes import CDLL, CFUNCTYPE, POINTER, c_char_p, c_int, c_void_p, string_at
from ctypes.util import find_library

seeds = {
    7: ((5,3,3,1),(5,3,2,1),(9,4,4,3,3)),
    8: ((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3)),
}

def maximal_supports(b,r):
    tags = []
    for p,q in product(range(r+1),repeat=2):
        for j in range(max(0,p+q-r),min(p,q)+1):
            if (p or q) and count(plus(b,pieri(p,q,j)))==3:
                tags.append((p,q,j))
    graph = nx.Graph()
    graph.add_nodes_from(range(len(tags)))
    for i,j in combinations(graph.nodes,2):
        if count(plus(b,pieri(*tags[i]),pieri(*tags[j])))==3:
            graph.add_edge(i,j)
    maximal = sorted((tuple(sorted(s)) for s in nx.find_cliques(graph)),
                     key=lambda s:(-len(s),s))
    return tags,maximal

def offset_system(b,r,tags,M):
    # S[i,j] counts entries <= j in the first i rows. Each nonboundary
    # S is an unrestricted integer offset, not a nonnegative tableau entry.
    n = r*M
    L,C,N = (rows(a,n) for a in repeat_rows(b,M))
    rowbase = [0]+list(accumulate(v-l for v,l in zip(N,L)))
    colbase = [0]+list(accumulate(C))
    U = [[0]*(n+1) for _ in range(n+1)]
    Lg = [0]*(n+1)
    for p,q,j in tags:
        p,q,j = M*p,M*q,M*j
        for i in range(1,p+1):
            Lg[i] += 1
        for h in range(1,q+1):
            U[h if h<=j else p+h-j][h] += 1
    G = [[0]*(n+1) for _ in range(n+1)]
    for i in range(1,n+1):
        a = 0
        for j in range(1,n+1):
            a += U[i][j]
            G[i][j] = G[i-1][j]+a

    k = 0
    S = {}
    for i,j in product(range(n+1),repeat=2):
        var,base = -1,0
        if i and j:
            if i==n:
                base = colbase[j]
            elif j>=i:
                base = rowbase[i]
            else:
                var,k = k,k+1
        S[i,j] = var,base,G[i][j]

    inequalities = []
    def add(base,g,terms):
        coeff = Counter()
        for sign,i,j in terms:
            v,c,s = S[i,j]
            base += sign*c
            g += sign*s
            if v>=0:
                coeff[v] += sign
        assert g>=0, ("invalid generator tableau",terms,g)
        a = tuple(sorted((v,z) for v,z in coeff.items() if z))
        inequalities.append((a,base,g))

    for i in range(1,n+1):
        for j in range(1,n+1):
            if j<=i:
                add(0,0,[(1,i,j),(-1,i-1,j),(-1,i,j-1),(1,i-1,j-1)])
            if i>=2:
                add(L[i-2]-L[i-1],Lg[i-1]-Lg[i],
                    [(1,i-1,j-1),(-1,i-2,j-1),(-1,i,j),(1,i-1,j)])
            if j>=2:
                add(0,0,[(1,i-1,j-1),(-1,i-1,j-2),(-1,i,j),(1,i,j-1)])
    return k,inequalities

def tight_set_text(k,system):
    tight = {}
    for a,c,g in system:
        if g==0:
            tight[a] = min(c,tight.get(a,c))
    eqs = []
    for a,c in tight.items():
        if not a and c>=0:
            continue
        eqs.append(str(c)+''.join('%+d*x%d'%(z,v) for v,z in a)+' >= 0')
    return ('{ ['+','.join('x%d'%i for i in range(k))+'] : '+
            (' and '.join(eqs) or '1=1')+' }')

def eventual_offsets(b,r,tags,M,cap=7):
    k,system = offset_system(b,r,tags,M)
    lib = CDLL(find_library("isl"))
    libc = CDLL(None)
    libc.free.argtypes = [c_void_p]
    libc.free.restype = None
    ptr = c_void_p
    def fn(name,rest,*args):
        f = getattr(lib,"isl_"+name)
        f.restype,f.argtypes = rest,list(args)
        return f
    ctx = fn("ctx_alloc",ptr)()
    read = fn("set_read_from_str",ptr,ptr,c_char_p)
    s = read(ctx,tight_set_text(k,system).encode())
    assert s, "ISL did not parse tight inequalities"
    s = fn("set_detect_equalities",ptr,ptr)(s)
    assert s
    bounded = fn("set_is_bounded",c_int,ptr)(s)
    assert bounded>=0
    if not bounded:
        fn("set_free",ptr,ptr)(s)
        fn("ctx_free",None,ptr)(ctx)
        return "unbounded",None,None

    getval = fn("point_get_coordinate_val",ptr,ptr,c_int,c_int)
    valstr = fn("val_to_str",ptr,ptr)
    valfree = fn("val_free",ptr,ptr)
    pointfree = fn("point_free",ptr,ptr)
    callback_type = CFUNCTYPE(c_int,ptr,ptr)
    points,errors = [],[]
    @callback_type
    def visit(pt,_):
        try:
            v = []
            for i in range(k):
                val = getval(pt,3,i) # isl_dim_set
                text = valstr(val)
                v.append(int(string_at(text)))
                libc.free(text)
                valfree(val)
            points.append(tuple(v))
            return -1 if len(points)>=cap else 0
        except Exception as e:
            errors.append(repr(e))
            return -1
        finally:
            pointfree(pt)
    status = fn("set_foreach_point",c_int,ptr,callback_type,ptr)(s,visit,None)
    fn("set_free",ptr,ptr)(s)
    fn("ctx_free",None,ptr)(ctx)
    assert not errors,errors
    assert status==0 or len(points)==cap,status
    assert len(set(points))==len(points)

    thresholds = []
    for v in points:
        t = 0
        for a,c,g in system:
            slack = c+sum(z*v[i] for i,z in a)
            if g:
                t = max(t,-(slack//g))
            else:
                assert slack>=0
        thresholds.append(t)
    return (len(points) if len(points)<cap else str(cap)+"+",
            sorted(thresholds),points if len(points)==cap else None)
'''
with NamedTemporaryFile(mode="w",suffix=".py",prefix="ktt_maxsupport_",delete=False) as f:
    f.write(source)
    print("reusable module:",f.name,flush=True)
exec(source)

import multiprocessing as mp
import traceback
print("exact solver libraries:",{s:find_library(s) for s in ("isl","z3")},flush=True)
jobs = []
for r,seed in seeds.items():
    b = tuple(map(columns,seed))
    tags,maximal = maximal_supports(b,r)
    print("rank",r,"generator indices:",list(enumerate(tags)),flush=True)
    print("maximal support sizes:",dict(Counter(map(len,maximal))),flush=True)
    for ix in maximal:
        ts = tuple(tags[i] for i in ix)
        gs = tuple(pieri(*s) for s in ts)
        key = (r,hex(sum(1<<i for i in ix)))
        dims = dimensions(b,gs,r)
        print(key,"size",len(ts),"(d1,eventual dimension,sufficient t)",dims,flush=True)
        jobs.append((key,b,r,ts,2))

def runjob(conn,args):
    try:
        conn.send(("OK",eventual_offsets(*args)))
    except Exception:
        conn.send(("ERROR",traceback.format_exc()))
    finally:
        conn.close()

if find_library("isl"):
    ctx = mp.get_context("fork")
    # Two controls: catch orientation, scaling or slack-sign errors before
    # interpreting a maximal support. No finite t cutoff is used.
    b = tuple(map(columns,seeds[7]))
    jobs[:0] = [(("control",M),b,7,((3,4,2),(6,6,5)),M) for M in (1,2)]
    for key,b,r,tags,M in jobs:
        remaining = 275-(monotonic()-started)
        if remaining<3:
            print("time budget reached before",key,flush=True)
            break
        rx,tx = ctx.Pipe(False)
        proc = ctx.Process(target=runjob,args=(tx,(b,r,tags,M)))
        proc.start()
        tx.close()
        if rx.poll(min(22,remaining)):
            try:
                status,res = rx.recv()
            except EOFError:
                status,res = "worker exited",proc.exitcode
            print(key,"scale",M,status,res,flush=True)
            if status=="OK" and key[0]=="control":
                assert res[0]=={1:3,2:6}[M],res
        else:
            print(key,"scale",M,"exact enumeration timed out (not an exclusion)",flush=True)
            proc.terminate()
        proc.join()
        rx.close()
```
