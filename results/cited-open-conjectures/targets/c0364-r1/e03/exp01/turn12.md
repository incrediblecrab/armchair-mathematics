```python
import ctypes as C, ctypes.util as U, multiprocessing as mp, time, traceback
from itertools import combinations as ch, combinations_with_replacement as cwr
from functools import reduce, lru_cache
from collections import Counter
from math import gcd
import numpy as np

start=time.monotonic()
P,I,S=C.c_void_p,C.c_int,C.c_char_p
lib=C.CDLL(U.find_library("isl"))
def bind(n,r,*a):
    f=getattr(lib,"isl_"+n); f.restype=r; f.argtypes=list(a); return f
newctx=bind("ctx_alloc",P)
br=bind("basic_set_read_from_str",P,P,S); detect=bind("basic_set_detect_equalities",P,P)
red=bind("basic_set_remove_redundancies",P,P)
em=bind("basic_set_equalities_matrix",P,P,I,I,I,I,I)
im=bind("basic_set_inequalities_matrix",P,P,I,I,I,I,I)
nr=bind("mat_rows",I,P); nc=bind("mat_cols",I,P)
ve=bind("mat_get_element_val",P,P,I,I); vs=bind("val_to_str",P,P)
vf=bind("val_free",P,P); mf=bind("mat_free",P,P); bf=bind("basic_set_free",P,P)
sr=bind("set_read_from_str",P,P,S); sub=bind("set_subtract",P,P,P)
scopy=bind("set_copy",P,P); sf=bind("set_free",P,P)
sample=bind("set_sample_point",P,P); empty=bind("set_is_empty",I,P)
inter=bind("set_intersect",P,P,P); void=bind("point_is_void",I,P)
pc=bind("point_get_coordinate_val",P,P,I,I); pf=bind("point_free",P,P)
libc=C.CDLL(None); libc.free.argtypes=[P]; libc.free.restype=None
def integer(v):
    assert v
    p=vs(v); assert p
    try: return int(C.string_at(p))
    finally: libc.free(p); vf(v)
def matrix(m):
    assert m
    w=nc(m)
    out=[tuple(integer(ve(m,i,j)) for j in range(1,w)) for i in range(nr(m))]
    mf(m); return out
def prim(r):
    g=reduce(gcd,r,0) or 1
    return tuple(a//g for a in r)
def dot(a,b): return sum(i*j for i,j in zip(a,b))
@lru_cache(None)
def ex(r):
    return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'
def text(k,cs,rat=False):
    return ('{ '+('rat: ' if rat else '')+'['+','.join('x%d'%i for i in range(k))+'] : '+' and '.join(cs)+' }').encode()
def pt(q,k):
    assert q
    p=sample(q); assert p
    try:
        e=void(p); assert e in (0,1)
        return None if e else tuple(integer(pc(p,3,j)) for j in range(k))
    finally: pf(p)
def eg(a,b):
    if not b: return abs(a),1 if a>=0 else -1,0
    d,u,v=eg(b,a%b); return d,v,u-(a//b)*v
def lattice(E,N):
    B=[tuple(int(i==j) for i in range(N)) for j in range(N)]
    for r in E:
        a=[dot(r,b) for b in B]
        if not any(a): continue
        j=next(j for j,v in enumerate(a) if v)
        a[0],a[j]=a[j],a[0]; B[0],B[j]=B[j],B[0]
        for j,t in enumerate(a[1:],1):
            if not t: continue
            s=a[0]; d,u,v=eg(s,t); b,c=B[0],B[j]
            B[0]=tuple(u*x+v*y for x,y in zip(b,c))
            B[j]=tuple(-(t//d)*x+(s//d)*y for x,y in zip(b,c)); a[0]=d
        B=B[1:]
    return B
def rank(rr):
    piv={}
    for v in rr:
        for i in range(len(v)):
            if not v[i]: continue
            if i not in piv:
                piv[i]=v; break
            u=piv[i]; g=gcd(u[i],v[i]); s,t=u[i]//g,v[i]//g
            v=prim(tuple(s*a-t*b for a,b in zip(v,u)))
    return len(piv)

@lru_cache(None)
def LR(la,mu,nu):
    n=len(la)
    if sum(la)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(la,nu)): return 0
    @lru_cache(None)
    def row(i,u,prev):
        if i==n: return int(u==mu)
        w=nu[i]-la[i]; gap=la[i-1]-la[i] if i else w
        cnt=[0]*n
        def letters(j,left,upper):
            if j>i:
                return 0 if left else row(i+1,tuple(a+b for a,b in zip(u,cnt)),tuple(cnt))
            hi=min(left,mu[j]-u[j],upper-(w-left))
            if j: hi=min(hi,u[j-1]-u[j])
            a=0
            for cnt[j] in range(left if j==i else 0,hi+1):
                a+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0
            return a
        return letters(0,w,gap)
    return row(0,(0,)*n,(0,)*n)

def horn(n):
    rows=[]
    for r in range(1,n):
        ss=list(ch(range(n),r))
        ps={t:tuple(a-i for i,a in reversed(list(enumerate(t)))) for t in ss}
        for a in ss:
            for b in ss:
                for c in ss:
                    if LR(ps[a],ps[b],ps[c])==1:
                        rows.append(tuple(n*sum(i<h for i in q)-r*h
                                          for q in (a,b,tuple(n-1-i for i in c)) for h in range(1,n)))
    return rows

def classify(n):
    ctx=newctx(); N=n*(n+1)//2+n-2
    eye=np.eye(N,dtype=np.int64); zero=np.zeros(N,dtype=np.int64)
    L=list(eye[:n-1]); ix={(i,j):a for a,(i,j) in enumerate(
        ((i,j) for i in range(n) for j in range(i+1) if (i,j)!=(n-1,n-1)),n-1)}
    def v(i,j): return eye[ix[i,j]] if (i,j) in ix else zero
    def sm(seq): return sum(seq,zero)
    la=[sm(L[i:]) for i in range(n)]
    mu=[sm(v(i,j) for i in range(n)) for j in range(n)]
    nu=[la[i]+sm(v(i,j) for j in range(n)) for i in range(n)]
    bd=[[tuple(map(int,r)) for r in z] for z in (la,mu,nu)]
    G=L+[mu[i]-mu[i+1] for i in range(n-1)]+[nu[i]-nu[i+1] for i in reversed(range(n-1))]
    Q=list(eye)
    for i in range(1,n):
        for j in range(i+1): Q.append(L[i-1]+sm(v(i-1,a) for a in range(j))-sm(v(i,a) for a in range(j+1)))
        for j in range(1,i+1): Q.append(sm(v(a,j-1) for a in range(i))-sm(v(a,j) for a in range(i+1)))
    base=[ex(tuple(map(int,r)))+'>=0' for r in Q]
    walls=[ex(tuple(map(int,r)))+'=0' for r in G]
    @lru_cache(None)
    def ker(r):
        return tuple(r[ix[i,j]]-r[ix[i,0]]-r[ix[n-1,j]]+r[ix[n-1,0]]
                     for i in range(1,n-1) for j in range(1,i+1))
    masks=[s for k in range(1,n) for s in ch(range(1,n),k)]
    H=horn(n); supports={sum(1<<j for j,v in enumerate(r) if v) for r in H}
    todo=[]; h2=Counter(); fails=[]; strata=Counter()
    for T in cwr(masks,3):
        dual=tuple(sorted((tuple(sorted(n-h for h in s)) for s in T),key=lambda s:(len(s),s)))
        if T>dual: continue
        mult=1+(T!=dual)
        ids=tuple((n-1)*a+h-1 for a,z in enumerate(T) for h in z)
        bits=sum(1<<i for i in ids); k=len(ids)
        if not all(bits&h for h in supports): continue
        b=detect(br(ctx,text(N,base+[w for j,w in enumerate(walls) if not bits>>j&1],True))); assert b
        E=matrix(em(b,0,1,2,3,4))
        d=(n-1)*(n-2)//2-rank(ker(r) for r in E)
        if N-len(E)-d!=k:
            bf(b); continue
        strata[d]+=mult
        if d==2:
            b=red(b); B=lattice(E,N)
            A={prim(tuple(dot(r,v) for v in B)) for r in matrix(im(b,0,1,2,3,4))}
            assert (0,)*len(B) not in A and rank(A)==len(B)
            y=pt(sr(ctx,text(len(B),[ex(r)+'=1' for r in A])),len(B))
            if y is None: fails.append(T)
            else:
                x=tuple(dot(y,r) for r in zip(*B))
                abc=tuple(tuple(dot(x,r) for r in z) for z in bd); f=LR(*abc); h2[f]+=mult
                if f<=3: print("INTERIOR HIT",n,T,abc,f,LR(*(tuple(2*a for a in z) for z in abc)),flush=True)
        if d>=3: todo.append((n,d,k,T,ids,mult))
        bf(b)
    print("rank",n,"strict Horn patterns by dimension",sorted(strata.items()),
          "d=2 complete interior-generator coefficients",sorted(h2.items()),"unfinished",fails,flush=True)
    return H,sorted(todo)

def triple(n,T,x):
    it=iter(x)
    a,b,c=[tuple(sum(v for h,v in hv if i<h) for i in range(n))
           for hv in [[(h,next(it)) for h in s] for s in T]]
    t,r=divmod(sum(a+b+c),n); assert not r
    return a,b,tuple(t-z for z in reversed(c))

def experiment(item,H):
    n,d,k,T,ix,mult=item; ctx=newctx()
    axis=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    raw={prim(tuple(r[i] for i in ix)) for r in H}|set(axis)
    b=red(br(ctx,text(k,[ex(r)+'>=0' for r in sorted(raw)],True))); assert b
    A=matrix(im(b,0,1,2,3,4)); bf(b)
    h=sum(T,()); g=reduce(gcd,h,n); nn=n//g; h=tuple(v//g for v in h)
    p=next((i for i,a in enumerate(h) if gcd(a,nn)==1),None)
    if p is None:
        cols=[v[:-1] for v in lattice([h+(-nn,)],k+1)]
        B=list(zip(*cols))
    else:
        inv=pow(h[p],-1,nn); B=axis.copy()
        B[p]=tuple(nn if j==p else (-inv*h[j]+nn//2)%nn-nn//2 for j in range(k))
    assert all(dot(h,c)%nn==0 for c in zip(*B))
    def pull(r): return tuple(dot(r,c) for c in zip(*B))
    A=sorted(set(prim(pull(r)) for r in A)); forms=[ex(r) for r in A]
    base=[s+'>=1' for s in forms]; degree=pull((1,)*k); dg=ex(degree)
    def read(cs):
        q=sr(ctx,text(k,cs)); assert q; return q
    rem=read(base); X=[]; freq=Counter(); hits=[]; best=None; bound=k+5
    while True:
        e=empty(rem); assert e in (0,1)
        if e: break
        while True:
            y=pt(inter(scopy(rem),read([dg+'<=%d'%bound])),k)
            if y is not None: break
            bound+=max(4,bound//4)
        w=tuple(dot(r,y) for r in A)
        assert min(w)>0 and not any(all(a<=b for a,b in zip(u,w)) for u in X)
        # Exact minimum degree in the principal down-set of y. A nonzero
        # semigroup difference has strictly positive total gap.
        cs=base+[s+'<=%d'%v for s,v in zip(forms,w)]
        lo,hi=k,dot(degree,y); z=y
        while lo<hi:
            mid=(lo+hi)//2
            q=pt(read(cs+[dg+'<=%d'%mid]),k)
            if q is None: lo=mid+1
            else:
                z=q; hi=dot(degree,z); assert lo<=hi<=mid
        assert dot(degree,z)==lo
        w0=tuple(dot(r,z) for r in A)
        assert all(1<=a<=b for a,b in zip(w0,w))
        assert not any(all(a<=b for a,b in zip(w0,u)) for u in X)
        X.append(w0)
        x=tuple(dot(r,z) for r in B); abc=triple(n,T,x); f=LR(*abc); freq[f]+=1
        if best is None or f<best[0]: best=f,x,abc
        if f<=3: hits.append((x,abc,f,LR(*(tuple(2*j for j in a) for a in abc))))
        violated=[s+'>=%d'%v for s,v in zip(forms,w0) if v>1]
        if not violated: break
        rem=sub(rem,read(violated)); assert rem
    sf(rem)
    return sorted(freq.items()),best,hits

groups={}; todo=[]
for n in (4,5):
    H,ls=classify(n); groups[n]=H; todo+=ls
def worker(pipe,item):
    try: pipe.send(('complete',experiment(item,groups[item[0]])))
    except Exception: pipe.send(('error',traceback.format_exc()))
    finally: pipe.close()
mpc=mp.get_context('fork'); stats=Counter(); gs=Counter(); misses=[]; witnesses={}
for idx,item in enumerate(todo):
    n,d,k,T,ix,mult=item
    if time.monotonic()-start>267:
        print("budget reached at",idx,"of",len(todo)); break
    recv,send=mpc.Pipe(False); proc=mpc.Process(target=worker,args=(send,item))
    proc.start(); send.close()
    if recv.poll(min(24,max(1,273-(time.monotonic()-start)))):
        status,ans=recv.recv(); proc.join()
    else:
        proc.terminate(); proc.join(); status,ans='timeout',None
    recv.close()
    if status=='complete':
        freq,best,hits=ans; stats[n,d,best[0]]+=mult
        for f,m in freq: gs[n,d,f]+=mult*m
        if (n,d) not in witnesses or best[0]<witnesses[n,d][0]: witnesses[n,d]=(best[0],T,*best[1:])
        if hits: print('CANDIDATES',n,d,T,hits,flush=True)
    else:
        misses.append((idx,n,d,T,status))
        if ans: print("error detail",ans,flush=True)
print('target representatives',len(todo),'completed face minima',sorted(stats.items()))
print('generator histogram',sorted(gs.items()),'unfinished',misses)
print('attained minima',witnesses)
```
