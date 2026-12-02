```python
import ctypes as C, ctypes.util as U, multiprocessing as mp, time, traceback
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
ve=bind("mat_get_element_val",P,P,I,I)
vstr=bind("val_to_str",P,P); vf=bind("val_free",P,P)
mf=bind("mat_free",P,P); bf=bind("basic_set_free",P,P)
sr=bind("set_read_from_str",P,P,S); sub=bind("set_subtract",P,P,P)
scopy=bind("set_copy",P,P); sf=bind("set_free",P,P)
lex=bind("set_lexmin",P,P); sample=bind("set_sample_point",P,P)
isempty=bind("set_is_empty",I,P)
void=bind("point_is_void",I,P); pc=bind("point_get_coordinate_val",P,P,I,I)
pf=bind("point_free",P,P); intersect=bind("set_intersect",P,P,P)
libc=C.CDLL(None); libc.free.argtypes=[P]; libc.free.restype=None
def iv(v):
    assert v
    p=vstr(v); assert p
    try: return int(C.string_at(p))
    finally: libc.free(p); vf(v)
def prim(r):
    g=reduce(gcd,r,0) or 1
    return tuple(a//g for a in r)
def dot(a,b): return sum(i*j for i,j in zip(a,b))
def ex(r):
    return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'
def eg(a,b):
    if b==0: return a,1,0
    d,u,v=eg(b,a%b); return d,v,u-(a//b)*v

@lru_cache(None)
def LR(la,mu,nu):
    n=len(la)
    if sum(la)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(la,nu)): return 0
    @lru_cache(None)
    def row(i,u,prev):
        if i==n: return int(u==mu)
        w=nu[i]-la[i]; gap=la[i-1]-la[i] if i else w; cnt=[0]*n
        def letters(j,left,upper):
            if j>i:
                return 0 if left else row(i+1,tuple(a+b for a,b in zip(u,cnt)),tuple(cnt))
            hi=min(left,mu[j]-u[j],upper-(w-left))
            if j: hi=min(hi,u[j-1]-u[j])
            ans=0
            for cnt[j] in range(left if j==i else 0,hi+1):
                ans+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0
            return ans
        return letters(0,w,gap)
    return row(0,(0,)*n,(0,)*n)

horn=[]
for r in range(1,6):
    ss=list(combinations(range(6),r))
    ps={t:tuple(a-i for i,a in reversed(list(enumerate(t)))) for t in ss}
    for a in ss:
        for b in ss:
            for c in ss:
                if LR(ps[a],ps[b],ps[c])==1:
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
    k=sum(map(len,T)); ctx=newctx()
    axis=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    ix=[5*a+h-1 for a,z in enumerate(T) for h in z]
    H={prim(tuple(r[j] for j in ix)) for r in horn}|set(axis)
    assert (0,)*k not in H
    names=','.join('x%d'%i for i in range(k))
    b=red(br(ctx,('{ rat: ['+names+'] : '+' and '.join(ex(r)+'>=0' for r in sorted(H))+' }').encode()))
    assert b
    m=imat(b,0,1,2,3,4); assert m and nc(m)==k+1
    A=[tuple(iv(ve(m,i,j+1)) for j in range(k)) for i in range(nr(m))]
    mf(m); bf(b)
    h=sum(T,()); g=reduce(gcd,h,6); n=6//g; h=tuple(v//g for v in h)
    p=next((i for i,v in enumerate(h) if gcd(v,n)==1),None)
    if p is not None:
        inv=pow(h[p],-1,n)
        B=axis.copy()
        B[p]=tuple(n if j==p else (-inv*h[j]+n//2)%n-n//2 for j in range(k))
    else:
        cols=axis.copy(); w=list(h)
        for j in range(1,k):
            a,b=w[0],w[j]; d,u,v=eg(a,b)
            c,e=cols[0],cols[j]
            cols[0]=tuple(u*s+v*t for s,t in zip(c,e))
            cols[j]=tuple(-(b//d)*s+(a//d)*t for s,t in zip(c,e))
            w[0],w[j]=d,0
            if gcd(d,n)==1:
                for i in range(j+1,k):
                    f=(-pow(d,-1,n)*w[i]+n//2)%n-n//2
                    cols[i]=tuple(s+f*t for s,t in zip(cols[i],cols[0]))
                break
        cols[0]=tuple(n*v for v in cols[0]); B=list(zip(*cols))
    assert all(dot(h,c)%n==0 for c in zip(*B))
    def pull(r): return tuple(dot(r,c) for c in zip(*B))
    A=sorted(set(prim(pull(r)) for r in A))
    forms=[ex(r) for r in A]; degree=pull((1,)*k)
    header='{ [d,'+names+'] : '
    def read(cs):
        u=sr(ctx,(header+' and '.join(cs)+' }').encode()); assert u; return u
    base=['d='+ex(degree)]+[s+'>=1' for s in forms]
    def pt(q):
        z=sample(q); assert z
        try:
            v=void(z); assert v in (0,1)
            if v: return None
            return tuple(iv(pc(z,3,j+1)) for j in range(k))
        finally: pf(z)
    rem=read(base); X=[]; F=Counter(); hits=[]; best=None; corrections=Counter()
    while True:
        empty=isempty(rem); assert empty in (0,1)
        if empty: break
        y=pt(scopy(rem))
        def valid(y):
            if y is None: return False
            w=tuple(dot(r,y) for r in A)
            return min(w)>=1 and not any(all(a<=b for a,b in zip(u,w)) for u in X)
        if not valid(y) or dot(degree,y)>150:
            # Compact slices avoid unreliable large-coordinate unbounded samples.
            corrections['bounded_sample']+=1
            bound=2*k
            while True:
                q=intersect(scopy(rem),read(['d<=%d'%bound]))
                y=pt(q)
                if valid(y): break
                bound*=2
                assert bound<1000000,('empty bounded samples on nonempty set',len(X))
        w=tuple(dot(r,y) for r in A)
        cs=base+[s+'<=%d'%u for s,u in zip(forms,w)]
        z=pt(lex(read(cs)))
        if not valid(z) or not all(dot(r,z)<=v for r,v in zip(A,w)):
            corrections['bounded_minimum']+=1
            lo,hi=k,dot(degree,y); z=y
            while lo<hi:
                mid=(lo+hi)//2
                zz=pt(read(cs+['d<=%d'%mid]))
                if zz is None: lo=mid+1
                else: hi=mid; z=zz
            assert dot(degree,z)==lo and valid(z)
        wz=tuple(dot(r,z) for r in A)
        assert all(1<=a<=b for a,b in zip(wz,w))
        assert not any(all(a<=b for a,b in zip(wz,u)) for u in X)
        X.append(wz)
        x=tuple(dot(r,z) for r in B); abc=triple(T,x)
        f=LR(*abc); F[f]+=1
        if best is None or f<best[0]: best=f,x,abc
        if f<=3: hits.append((x,abc,f,LR(*(tuple(2*j for j in a) for a in abc))))
        violated=[s+'>=%d'%v for s,v in zip(forms,wz) if v>1]
        if not violated: break
        rem=sub(rem,read(violated)); assert rem
    sf(rem)
    return sorted(F.items()),best,hits,dict(corrections)

def worker(pipe,T):
    try: pipe.send(('complete',experiment(T)))
    except Exception: pipe.send(('error',traceback.format_exc()))
    finally: pipe.close()
cases={3:[('24','234','234'),('123','145','2345'),('13','123','12345')],
       4:[('124','125','1345'),('14','1235','1245'),('23','1234','1234'),
          ('23','1235','2345'),('23','135','12345'),('123','123','12345'),
          ('123','125','12345'),('3','12345','12345'),('12','12345','12345')],
       5:[('124','124','1234'),('124','124','1235'),('124','134','1234')]}
mpc=mp.get_context('fork'); stats=Counter(); gs=Counter(); start=time.monotonic()
for d,cs in cases.items():
    for code in cs:
        T=tuple(tuple(map(int,s)) for s in code)
        dual=tuple(sorted((tuple(sorted(6-h for h in s)) for s in T),key=lambda s:(len(s),s)))
        mult=1+(T!=dual)
        recv,send=mpc.Pipe(False); proc=mpc.Process(target=worker,args=(send,T))
        t=time.monotonic(); proc.start(); send.close()
        if recv.poll(min(30,max(1,276-(t-start)))):
            status,ans=recv.recv(); proc.join()
        else:
            proc.terminate(); proc.join(); status,ans='timeout',None
        recv.close()
        if status=='complete':
            freq,best,hits,cor=ans; stats[d,best[0]]+=mult
            for f,m in freq: gs[d,f]+=mult*m
            print(d,code,'complete',freq,'corrections',cor,'sec',round(time.monotonic()-t,2),flush=True)
            if hits: print('CANDIDATES',hits,flush=True)
        else: print(d,code,status,ans,flush=True)
print('face minima',sorted(stats.items()),'generator counts',sorted(gs.items()))
```
