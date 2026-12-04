```python
from itertools import combinations_with_replacement as cwr, combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import ctypes as C, random, time

def dual(p): return tuple(p[0]-x for x in p[::-1])
def comp(t,p): return tuple(t-x for x in p[::-1])
def boundary(s):
    t,r=divmod(sum(map(sum,s)),6)
    assert r==0
    return s[0],s[1],comp(t,s[2])

def tableaux(p,q,r):
    n=len(p); used=[0]*n; rows=[]
    def visit(i):
        if i==n:
            if tuple(used)==q: yield tuple(rows)
            return
        prev=rows[-1] if rows else (0,)*n
        w=r[i]-p[i]
        caps=[min(w,q[j]-used[j],used[j-1]-used[j] if j else w) for j in range(i+1)]
        tail=[0]*(i+2)
        for j in range(i,-1,-1): tail[j]=tail[j+1]+caps[j]
        row=[0]*n
        def put(j,left,b):
            if j==i+1:
                if left: return
                rows.append(tuple(row))
                for k,v in enumerate(row): used[k]+=v
                yield from visit(i+1)
                for k,v in enumerate(row): used[k]-=v
                rows.pop()
            else:
                for z in range(max(0,left-tail[j+1]),min(left,caps[j],b)+1):
                    row[j]=z
                    yield from put(j+1,left-z,b-z+prev[j])
        yield from put(0,w,p[i-1]-p[i] if i else w)
    if sum(p)+sum(q)==sum(r) and all(a<=b for a,b in zip(p,r)):
        yield from visit(0)

def atomlist():
    A=[]
    for t in range(1,5):
        ps=sorted(a[::-1]+(0,) for a in cwr(range(t+1),5))
        def norm(p):
            x=(t,)+p
            return sum((a-b)**2 for a,b in zip(x,x[1:]))
        di=defaultdict(list)
        meta=[(p,sum(p),norm(p)) for p in ps]
        for p,a,b in meta: di[a,b].append(p)
        fresh=set()
        for i,(p,a,b) in enumerate(meta):
            for q,c,d in meta[i:]:
                for r in di.get((6*t-a-c,t*t+2-b-d),()):
                    if q>r or next(tableaux(p,q,comp(t,r)),None) is None: continue
                    s=(p,q,r)
                    for u,h in A:
                        v=tuple(tuple(x-y for x,y in zip(f,g)) for f,g in zip(s,h))
                        if all(f[0]<=t-u and all(x>=y for x,y in zip(f,f[1:])) for f in v):
                            if next(tableaux(*boundary(v)),None) is not None: break
                    else: fresh.update(permutations(s))
        A.extend((t,s) for s in sorted(fresh))
    return sorted(s for t,s in A)
A=atomlist()
def orbit(s):
    return {h for u in (s,tuple(map(dual,s))) for h in permutations(u)}
reps=[s for s in A if s==min(orbit(s))]
print("atom seeds (three arms, trailing zeroes omitted; '-' is empty):",
      [".".join("".join(map(str,p)).rstrip("0") or "-" for p in s) for s in reps],flush=True)
assert {x for s in reps for x in orbit(s)}==set(A) and len(A)==112
idx={s:i for i,s in enumerate(A)}
G=[[idx[tuple(dual(s[j]) if d else s[j] for j in perm)] for s in A]
   for d in (0,1) for perm in permutations(range(3))]
def supports(k):
    return [s for s in combinations(range(len(A)),k)
            if all(s<=tuple(sorted(g[j] for j in s)) for g in G[1:])]

@lru_cache(None)
def geom(n):
    V=[(i,j) for i in range(2,n) for j in range(1,i)]
    vid={v:k for k,v in enumerate(V)}
    R=[]
    for i in range(2,n+1):
        for j in range(1,i):
            R.extend([((i,j),(i-1,j-1),(i-1,j),(i,j-1)),
                      ((i-1,j-1),(i-1,j),(i-2,j-1),(i,j)),
                      ((i-1,j),(i,j),(i-1,j-1),(i,j+1))])
    forms=["".join(("+" if k<2 else "-")+"x"+str(vid[v]) for k,v in enumerate(rh) if v in vid).lstrip("+") for rh in R]
    return V,R,forms

@lru_cache(None)
def slack(i,M):
    p,q,r=boundary(A[i]); T=next(tableaux(p,q,r))
    n=6*M; H={}
    for u in range(n+1):
        for j in range(u+1):
            H[u,j]=sum(p[k//M]+sum(T[k//M][l//M] for l in range(k%M,j,M))
                       for k in range(u))
    assert all(H[n,j]==M*sum(p)+sum(q[k//M] for k in range(j)) for j in range(n+1))
    v=tuple(H[a]+H[b]-H[c]-H[d] for a,b,c,d in geom(n)[1])
    assert min(v)>=0
    return v

lib=C.CDLL("libisl.so.23"); ptr=C.c_void_p
cbtype=C.CFUNCTYPE(C.c_int,ptr,ptr)
def fn(name,rest,*args):
    f=getattr(lib,"isl_"+name); f.restype=rest; f.argtypes=list(args); return f
ctx=fn("ctx_alloc",ptr)()
fn("options_set_on_error",C.c_int,ptr,C.c_int)(ctx,1)
reset=fn("ctx_reset_error",None,ptr)
read=fn("set_read_from_str",ptr,ptr,C.c_char_p)
bounded=fn("set_is_bounded",C.c_int,ptr)
scan=fn("set_foreach_point",C.c_int,ptr,cbtype,ptr)
freepoint=fn("point_free",ptr,ptr); freeset=fn("set_free",ptr,ptr)
errmsg=fn("ctx_last_error_msg",C.c_char_p,ptr)

def count(s,m,M,cap):
    V,_,forms=geom(6*M); iq=[]
    for f,col in zip(forms,zip(*(slack(i,M) for i in s))):
        if not f or any(a and b is None for a,b in zip(col,m)): continue
        rhs=-sum(a*b for a,b in zip(col,m) if b is not None)
        iq.append(f+">="+str(rhs))
    txt="{ ["+",".join("x"+str(i) for i in range(len(V)))+"]"+((" : "+" and ".join(iq)) if iq else "")+" }"
    S=read(ctx,txt.encode())
    if not S: raise RuntimeError(errmsg(ctx))
    try:
        b=bounded(S)
        if b<0: raise RuntimeError(errmsg(ctx))
        if not b: return cap
        z=0
        @cbtype
        def cb(pt,_):
            nonlocal z
            freepoint(pt); z+=1
            return -1 if z==cap else 0
        rc=scan(S,cb,None)
        if rc<0:
            if z!=cap: raise RuntimeError(errmsg(ctx))
            reset(ctx)
        return z
    finally: freeset(S)

S=supports(2); U=supports(3)
print("support orbits:",len(S),len(U),flush=True)
rng=random.Random(652); sample=rng.sample(U,30)
for M,m in [(1,(1,1,1)),(2,(1,1,1)),(1,(None,2,1)),(2,(None,2,1)),(2,(None,None,2))]:
    t=time.monotonic(); hist=Counter()
    for s in sample:
        c=count(s,m,M,4 if M==1 else 7); hist[c]+=1
        if None not in m:
            x=tuple(tuple(sum(a) for a in zip(*(A[i][k] for i in s))) for k in range(3))
            p,q,r=boundary(x)
            # Cross-check using ordinary scaling of the conjugate, not 2D.
            if M==2:
                def conj(v): return tuple(2*sum(z>=j for z in v) for j in range(1,v[0]+1))
                p,q,r=map(conj,(p,q,r)); n=max(map(len,(p,q,r)))
                p,q,r=(v+(0,)*(n-len(v)) for v in (p,q,r))
            from itertools import islice
            assert c==len(list(islice(tableaux(p,q,r),4 if M==1 else 7))), (s,m,c)
    print(M,m,sorted(hist.items()),"seconds",round(time.monotonic()-t,3),flush=True)
```
