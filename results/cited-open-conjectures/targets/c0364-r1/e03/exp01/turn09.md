```python
import ctypes as C, ctypes.util as U, multiprocessing as mp, time
from itertools import combinations
from functools import reduce, lru_cache
from collections import Counter
from math import gcd

P,I,S=C.c_void_p,C.c_int,C.c_char_p
lib=C.CDLL(U.find_library("isl"))
def bind(n,r,*a):
    f=getattr(lib,"isl_"+n); f.restype=r; f.argtypes=list(a); return f
newctx=bind("ctx_alloc",P)
br=bind("basic_set_read_from_str",P,P,S)
red=bind("basic_set_remove_redundancies",P,P)
imat=bind("basic_set_inequalities_matrix",P,P,I,I,I,I,I)
nr=bind("mat_rows",I,P); nc=bind("mat_cols",I,P)
ve=bind("mat_get_element_val",P,P,I,I); vn=bind("val_get_num_si",C.c_long,P)
vf=bind("val_free",P,P); mf=bind("mat_free",P,P); bf=bind("basic_set_free",P,P)
sr=bind("set_read_from_str",P,P,S); sub=bind("set_subtract",P,P,P)
scopy=bind("set_copy",P,P); sfree=bind("set_free",P,P)
lex=bind("set_lexmin",P,P); sample=bind("set_sample_point",P,P)
void=bind("point_is_void",I,P); coord=bind("point_get_coordinate_val",P,P,I,I)
pf=bind("point_free",P,P); nb=bind("set_n_basic_set",I,P)
def iv(v):
    assert v
    x=vn(v); vf(v); return x
def prim(r):
    g=reduce(gcd,r,0) or 1
    return tuple(a//g for a in r)
def dot(r,x): return sum(a*b for a,b in zip(r,x))
def expr(r):
    return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'

@lru_cache(None)
def LR(la,mu,nu):
    n=len(la)
    if sum(la)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(la,nu)): return 0
    @lru_cache(None)
    def row(i,used,prev):
        if i==n: return int(used==mu)
        width=nu[i]-la[i]; gap=la[i-1]-la[i] if i else width
        cnt=[0]*n
        def letters(j,left,upper):
            if j>i:
                return 0 if left else row(i+1,tuple(a+b for a,b in zip(used,cnt)),tuple(cnt))
            hi=min(left,mu[j]-used[j],upper-(width-left))
            if j: hi=min(hi,used[j-1]-used[j])
            ans=0
            for cnt[j] in range(left if j==i else 0,hi+1):
                ans+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0
            return ans
        return letters(0,width,gap)
    return row(0,(0,)*n,(0,)*n)

horn=[]
for r in range(1,6):
    ss=list(combinations(range(6),r))
    p={s:tuple(a-i for i,a in reversed(list(enumerate(s)))) for s in ss}
    for a in ss:
        for b in ss:
            for c in ss:
                if LR(p[a],p[b],p[c])==1:
                    horn.append(tuple(6*sum(i<h for i in q)-r*h
                                      for q in (a,b,tuple(5-i for i in c)) for h in range(1,6)))
assert len(horn)==521

def triple(T,x):
    it=iter(x)
    a,b,c=[tuple(sum(v for h,v in hv if i<h) for i in range(6))
           for hv in [[(h,next(it)) for h in s] for s in T]]
    t,r=divmod(sum(a+b+c),6); assert not r
    return a,b,tuple(t-z for z in reversed(c))

def experiment(T):
    ctx=newctx()
    h=sum(T,()); k=len(h)
    ix=[5*a+j-1 for a,s in enumerate(T) for j in s]
    axis=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    raw={prim(tuple(r[j] for j in ix)) for r in horn}|set(axis)
    assert (0,)*k not in raw
    names=','.join('x%d'%i for i in range(k))
    b=red(br(ctx,('{ rat: ['+names+'] : '+' and '.join(expr(r)+'>=0' for r in sorted(raw))+' }').encode()))
    assert b
    m=imat(b,0,1,2,3,4)
    facets=[tuple(iv(ve(m,i,j+1)) for j in range(k)) for i in range(nr(m))]
    mf(m); bf(b)
    # Free lattice coordinates. The pivot gap has coefficient 1 modulo n.
    g=reduce(gcd,h,6); n=6//g; h=tuple(v//g for v in h)
    p=next(i for i,v in enumerate(h) if gcd(v,n)==1)
    inv=pow(h[p],-1,n)
    def centered(a): return (a+n//2)%n-n//2
    B=axis.copy()
    B[p]=tuple(n if j==p else centered(-inv*h[j]) for j in range(k))
    def pull(r): return tuple(dot(r,c) for c in zip(*B))
    A=sorted(set(prim(pull(r)) for r in facets))
    forms=[expr(r) for r in A]
    degree=expr(pull((1,)*k))
    header='{ [d,'+names+'] : '
    def read(cs):
        u=sr(ctx,(header+' and '.join(cs)+' }').encode()); assert u; return u
    base=['d='+degree]+[s+'>=1' for s in forms]
    def pt(q):
        z=sample(q); assert z
        e=void(z); assert e in (0,1)
        y=None if e else tuple(iv(coord(z,3,j+1)) for j in range(k))
        pf(z); return y
    rem=read(base); X=[]; peak=0; freq=Counter(); hits=[]; best=None
    while True:
        peak=max(peak,nb(rem))
        y=pt(scopy(rem))
        if y is None: break
        w=tuple(dot(r,y) for r in A)
        assert min(w)>=1
        # A minimum-degree interior point dominated by y is globally minimal.
        # This optimization is over one basic set, not the disjunctive remainder.
        z=pt(lex(read(base+[s+'<=%d'%v for s,v in zip(forms,w)])))
        assert z is not None
        w0=tuple(dot(r,z) for r in A)
        assert all(1<=v<=u for v,u in zip(w0,w))
        assert not any(all(a<=b for a,b in zip(v,w0)) for v in X)
        X.append(w0)
        x=tuple(dot(r,z) for r in B)
        abc=triple(T,x); f=LR(*abc); freq[f]+=1
        if best is None or f<best[0]: best=(f,x,abc)
        if f<=3: hits.append((x,abc,f,LR(*(tuple(2*j for j in a) for a in abc))))
        # Exact set difference: only heights above one can cut the remainder.
        violated=[s+'>=%d'%v for s,v in zip(forms,w0) if v>1]
        if not violated: break
        rem=sub(rem,read(violated)); assert rem
    sfree(rem)
    return len(A),len(X),peak,sorted(freq.items()),best,hits

# These are exactly the 28 unfinished representatives in the prefix of turn 8.
codes=[
("123","124","124"),("123","124","134"),("123","124","135"),("123","124","234"),
("123","124","245"),("123","134","134"),("123","135","234"),("123","135","245"),
("123","234","245"),("123","235","235"),("123","235","245"),("123","245","245"),
("124","124","125"),("124","124","145"),("124","125","245"),("124","135","145"),
("124","145","234"),("124","145","235"),("125","134","235"),("125","135","135"),
("125","135","235"),("125","234","234"),("125","234","235"),("125","235","235"),
("13","124","1234"),("13","124","1245"),("13","124","1345"),("13","124","2345")]
def mask(s): return tuple(map(int,s))
def worker(pipe,T):
    try: pipe.send(("complete",experiment(T)))
    except Exception as e: pipe.send(("error",repr(e)))
    finally: pipe.close()
mpc=mp.get_context("fork")
start=time.monotonic(); stats=Counter(); gs=Counter(); misses=[]
for code in codes:
    if time.monotonic()-start>266: break
    T=tuple(map(mask,code))
    dual=tuple(sorted((tuple(sorted(6-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    mult=1+(dual!=T)
    recv,send=mpc.Pipe(False); proc=mpc.Process(target=worker,args=(send,T))
    t=time.monotonic(); proc.start(); send.close()
    if recv.poll(8):
        status,ans=recv.recv(); proc.join()
    else:
        proc.terminate(); proc.join(); status,ans="timeout",None
    recv.close()
    if status=="complete":
        nf,ng,peak,freq,best,hits=ans
        stats[best[0]]+=mult
        for f,num in freq: gs[f]+=mult*num
        print(code,"complete; generators",ng,"LR",freq,"peak pieces",peak,
              "sec",round(time.monotonic()-t,2),flush=True)
        for hit in hits: print("CANDIDATE",code,hit,flush=True)
    else:
        misses.append((code,status,ans))
print("newly completed faces by attained minimum",sorted(stats.items()),
      "generator histogram",sorted(gs.items()),"unfinished",misses)
```
