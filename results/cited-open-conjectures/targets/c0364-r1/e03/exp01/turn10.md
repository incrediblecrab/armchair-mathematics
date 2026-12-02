```python
import ctypes as C, ctypes.util as U, multiprocessing as mp, time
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
ve=bind("mat_get_element_val",P,P,I,I); vn=bind("val_get_num_si",C.c_long,P)
vf=bind("val_free",P,P); mf=bind("mat_free",P,P); bf=bind("basic_set_free",P,P)
sr=bind("set_read_from_str",P,P,S); sub=bind("set_subtract",P,P,P)
scopy=bind("set_copy",P,P); sf=bind("set_free",P,P)
lex=bind("set_lexmin",P,P); sample=bind("set_sample_point",P,P)
void=bind("point_is_void",I,P); pc=bind("point_get_coordinate_val",P,P,I,I)
pf=bind("point_free",P,P)
def iv(v):
    assert v
    x=vn(v); vf(v); return x
def matrix(m):
    assert m
    w=nc(m)
    a=[tuple(iv(ve(m,i,j)) for j in range(1,w)) for i in range(nr(m))]
    mf(m); return a
def prim(r):
    g=reduce(gcd,r,0) or 1
    return tuple(a//g for a in r)
def dot(a,b): return sum(i*j for i,j in zip(a,b))
@lru_cache(None)
def ex(r):
    return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'
def names(k): return ','.join('x%d'%i for i in range(k))
def basic(ctx,k,cs):
    b=br(ctx,('{ rat: ['+names(k)+'] : '+' and '.join(cs)+' }').encode())
    assert b; return b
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
    ss=list(ch(range(6),r))
    ps={t:tuple(a-i for i,a in reversed(list(enumerate(t)))) for t in ss}
    for a in ss:
        for b in ss:
            for c in ss:
                if LR(ps[a],ps[b],ps[c])==1:
                    horn.append(tuple(6*sum(i<h for i in q)-r*h
                                      for q in (a,b,tuple(5-i for i in c)) for h in range(1,6)))
assert len(horn)==521
supports={sum(1<<j for j,v in enumerate(r) if v) for r in horn}

eye=np.eye(25,dtype=int); zero=np.zeros(25,dtype=int)
L=list(eye[:5]); inds=[(i,j) for i in range(6) for j in range(i+1) if (i,j)!=(5,5)]
index={ij:k for k,ij in enumerate(inds,5)}
def v(i,j): return eye[index[i,j]] if (i,j) in index else zero
def sm(a): return sum(a,zero)
la=[sm(L[i:]) for i in range(6)]
mu=[sm(v(i,j) for i in range(6)) for j in range(6)]
nu=[la[i]+sm(v(i,j) for j in range(6)) for i in range(6)]
G=L+[mu[i]-mu[i+1] for i in range(5)]+[nu[i]-nu[i+1] for i in reversed(range(5))]
Q=L+list(eye[5:])
for i in range(1,6):
    for j in range(i+1): Q.append(L[i-1]+sm(v(i-1,a) for a in range(j))-sm(v(i,a) for a in range(j+1)))
    for j in range(1,i+1): Q.append(sm(v(a,j-1) for a in range(i))-sm(v(a,j) for a in range(i+1)))
base=[ex(tuple(map(int,r)))+'>=0' for r in Q]
walls=[ex(tuple(map(int,r)))+'=0' for r in G]
@lru_cache(None)
def ker(r):
    return tuple(r[index[i,j]]-r[index[i,0]]-r[index[5,j]]+r[index[5,0]]
                 for i in range(1,5) for j in range(1,i+1))
def wallcost(s):
    e=(0,)+s+(6,)
    return sum((b-a)*(b-a-1)//2 for a,b in zip(e,e[1:]))
masks=[s for k in range(1,6) for s in ch(range(1,6),k)]
ctx=newctx(); todo=[]
for T in cwr(masks,3):
    dual=tuple(sorted((tuple(sorted(6-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T>dual: continue
    ix=tuple(5*a+h-1 for a,z in enumerate(T) for h in z); k=len(ix)
    bits=sum(1<<i for i in ix)
    if not all(bits&h for h in supports): continue
    b=detect(basic(ctx,25,base+[w for j,w in enumerate(walls) if not bits>>j&1]))
    assert b
    E=matrix(em(b,0,1,2,3,4)); bf(b)
    d=10-rank(ker(r) for r in E)
    if d<3 or 25-len(E)-d!=k: continue
    if (d,k)==(4,9) and 10-sum(map(wallcost,T))==4: continue
    todo.append((d,k,T,ix,1+(T!=dual)))
todo.sort()
lists={d:[item for item in todo if item[0]==d] for d in range(3,11)}
print("representatives by actual dimension, omitting completed nominal (4,9):",
      {d:len(ls) for d,ls in lists.items()},flush=True)

def triple(T,x):
    it=iter(x)
    a,b,c=[tuple(sum(v for h,v in hv if i<h) for i in range(6))
           for hv in [[(h,next(it)) for h in s] for s in T]]
    t,r=divmod(sum(a+b+c),6); assert not r
    return a,b,tuple(t-z for z in reversed(c))

def experiment(item):
    d,k,T,ix,mult=item
    ctx=newctx()
    axis=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    raw={prim(tuple(r[j] for j in ix)) for r in horn}|set(axis)
    b=red(basic(ctx,k,[ex(r)+'>=0' for r in sorted(raw)])); assert b
    A=matrix(im(b,0,1,2,3,4)); bf(b)
    h=sum(T,()); g=reduce(gcd,h,6); n=6//g; h=tuple(v//g for v in h)
    p=next(i for i,v in enumerate(h) if gcd(v,n)==1); inv=pow(h[p],-1,n)
    B=axis.copy()
    B[p]=tuple(n if j==p else (-inv*h[j]+n//2)%n-n//2 for j in range(k))
    def pull(r): return tuple(dot(r,c) for c in zip(*B))
    A=sorted(set(prim(pull(r)) for r in A))
    forms=[ex(r) for r in A]
    header='{ [d,'+names(k)+'] : '
    def read(cs):
        u=sr(ctx,(header+' and '.join(cs)+' }').encode()); assert u; return u
    base=['d='+ex(pull((1,)*k))]+[s+'>=1' for s in forms]
    def pt(q):
        z=sample(q); assert z
        e=void(z); assert e in (0,1)
        y=None if e else tuple(iv(pc(z,3,j+1)) for j in range(k))
        pf(z); return y
    rem=read(base); X=[]; freq=Counter(); hits=[]; best=None
    while True:
        y=pt(scopy(rem))
        if y is None: break
        w=tuple(dot(r,y) for r in A); assert min(w)>=1
        z=pt(lex(read(base+[s+'<=%d'%v for s,v in zip(forms,w)]))); assert z is not None
        w0=tuple(dot(r,z) for r in A)
        assert all(1<=v<=u for v,u in zip(w0,w))
        assert not any(all(a<=b for a,b in zip(v,w0)) for v in X)
        X.append(w0)
        x=tuple(dot(r,z) for r in B); abc=triple(T,x); f=LR(*abc); freq[f]+=1
        if best is None or f<best[0]: best=(f,x,abc)
        if f<=3: hits.append((x,abc,f,LR(*(tuple(2*j for j in a) for a in abc))))
        violated=[s+'>=%d'%v for s,v in zip(forms,w0) if v>1]
        if not violated: break
        rem=sub(rem,read(violated)); assert rem
    sf(rem)
    return sorted(freq.items()),best,hits

def worker(pipe,item):
    try: pipe.send(("complete",experiment(item)))
    except Exception as e: pipe.send(("error",repr(e)))
    finally: pipe.close()
mpc=mp.get_context("fork"); stats=Counter(); gens=Counter(); pending=[]; prefix={}; witnesses={}
for d,ls in lists.items():
    for idx,item in enumerate(ls):
        if time.monotonic()-start>267: break
        k,T,mult=item[1],item[2],item[-1]
        recv,send=mpc.Pipe(False); proc=mpc.Process(target=worker,args=(send,item))
        proc.start(); send.close()
        if recv.poll(8):
            status,ans=recv.recv(); proc.join()
        else:
            proc.terminate(); proc.join(); status,ans="timeout",None
        recv.close(); prefix[d]=idx+1
        if status=="complete":
            freq,best,hits=ans; stats[d,k,best[0]]+=mult
            for f,m in freq: gens[d,k,f]+=mult*m
            if d not in witnesses or best[0]<witnesses[d][0]: witnesses[d]=(best[0],T,*best[1:])
            for hit in hits: print("CANDIDATE",d,idx,T,hit,flush=True)
        else: pending.append((d,idx,T,status))
        if (idx+1)%75==0: print("d",d,"processed",idx+1,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>267: break
print("processed prefix lengths",prefix,"unfinished within prefix",pending)
print("completed (actual dimension, gap count, attained minimum)",sorted(stats.items()))
print("minimal generators (actual dimension, gap count, LR coefficient)",sorted(gens.items()))
print("witnesses of minima",witnesses)
```
