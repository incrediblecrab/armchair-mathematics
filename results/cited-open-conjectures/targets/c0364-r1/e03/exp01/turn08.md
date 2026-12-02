```python
import ctypes as C, ctypes.util as U, re, time
from functools import reduce, lru_cache
from itertools import combinations as choose, combinations_with_replacement as cwr
from collections import Counter
from math import gcd
import numpy as np

start=time.monotonic()
P,I,S=C.c_void_p,C.c_int,C.c_char_p
def bind(lib,name,result,*args):
    f=getattr(lib,name); f.restype=result; f.argtypes=list(args); return f
isl=C.CDLL(U.find_library("isl"))
def ib(n,r,*a): return bind(isl,"isl_"+n,r,*a)
ctx=ib("ctx_alloc",P)()
br=ib("basic_set_read_from_str",P,P,S); detect=ib("basic_set_detect_equalities",P,P)
red=ib("basic_set_remove_redundancies",P,P)
em=ib("basic_set_equalities_matrix",P,P,I,I,I,I,I)
im=ib("basic_set_inequalities_matrix",P,P,I,I,I,I,I)
nr=ib("mat_rows",I,P); nc=ib("mat_cols",I,P)
ve=ib("mat_get_element_val",P,P,I,I); vn=ib("val_get_num_si",C.c_long,P)
vf=ib("val_free",P,P); mf=ib("mat_free",P,P); bf=ib("basic_set_free",P,P)
z3=C.CDLL(U.find_library("z3"))
def zb(n,r,*a): return bind(z3,"Z3_"+n,r,*a)
cfg=zb("mk_config",P); mk=zb("mk_context",P,P); cf=zb("del_config",None,P)
zf=zb("del_context",None,P); ev=zb("eval_smtlib2_string",S,P,S)
def iv(v):
    assert v
    x=vn(v); vf(v); return x
def matrix(m):
    assert m
    a=[tuple(iv(ve(m,i,j)) for j in range(1,nc(m))) for i in range(nr(m))]
    mf(m); return a
def gg(r): return reduce(gcd,r,0)
def prim(r):
    g=gg(r) or 1
    return tuple(v//g for v in r)
def dot(a,b): return sum(i*j for i,j in zip(a,b))
@lru_cache(None)
def ex(r):
    return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'
def zx(r):
    z=['x%d'%i if a==1 else '(- x%d)'%i if a==-1 else
       '(* %d x%d)'%(a,i) if a>0 else '(* (- %d) x%d)'%(-a,i)
       for i,a in enumerate(r) if a]
    return z[0] if len(z)==1 else '(+ '+' '.join(z)+')'
def basic(k,cs):
    b=br(ctx,('{ rat: ['+','.join('x%d'%i for i in range(k))+'] : '+' and '.join(cs)+' }').encode())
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
        width=nu[i]-la[i]; gap=la[i-1]-la[i] if i else width
        cnt=[0]*n
        def letters(j,left,upper):
            if j>i:
                if left: return 0
                return row(i+1,tuple(a+b for a,b in zip(u,cnt)),tuple(cnt))
            hi=min(left,mu[j]-u[j],upper-(width-left))
            if j: hi=min(hi,u[j-1]-u[j])
            ans=0
            for cnt[j] in range(left if j==i else 0,hi+1):
                ans+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0
            return ans
        return letters(0,width,gap)
    return row(0,(0,)*n,(0,)*n)

horn=[]
for r in range(1,6):
    ss=list(choose(range(6),r))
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
masks=[s for k in range(1,6) for s in choose(range(1,6),k)]
todo=[]
for T in cwr(masks,3):
    dual=tuple(sorted((tuple(sorted(6-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T>dual: continue
    ix=tuple(5*a+h-1 for a,z in enumerate(T) for h in z); k=len(ix)
    if k<=8: continue
    bits=sum(1<<i for i in ix)
    if not all(bits&h for h in supports): continue
    b=detect(basic(25,base+[w for j,w in enumerate(walls) if not bits>>j&1]))
    assert b
    E=matrix(em(b,0,1,2,3,4)); bf(b)
    d=10-rank(ker(r) for r in E)
    if d==3 and 25-len(E)-d==k: todo.append((k,T,ix,1+(T!=dual)))
todo.sort()
assert len(todo)==190

def facets(ix):
    k=len(ix)
    H={prim(tuple(r[i] for i in ix)) for r in horn}
    H.update(tuple(int(i==j) for j in range(k)) for i in range(k))
    b=red(basic(k,[ex(r)+'>=0' for r in sorted(H)])); assert b
    A=sorted(set(map(prim,matrix(im(b,0,1,2,3,4))))); bf(b); return A
def triple(T,x):
    it=iter(x)
    a,b,c=[tuple(sum(v for h,v in hv if i<h) for i in range(6))
           for hv in [[(h,next(it)) for h in s] for s in T]]
    t,r=divmod(sum(a+b+c),6); assert not r
    return a,b,tuple(t-z for z in reversed(c))
def lattice_rows(T,A):
    h=sum(T,()); g=reduce(gcd,h,6); n=6//g; h=tuple(v//g for v in h)
    B=[]
    for r in A:
        step=gg([n*a for a in r]+[h[i]*r[j]-h[j]*r[i] for j in range(len(r)) for i in range(j)])
        assert n%step==0
        opts=[tuple((a-c*v)//step for a,v in zip(r,h))+(c*n//step,)
              for c in range(-step,step+1) if all((a-c*v)%step==0 for a,v in zip(r,h))]
        B.append(min(opts,key=lambda s:sum(map(abs,s))))
    return h+(-n,),B
@lru_cache(None)
def shell(k,s):
    return np.array([tuple(b-a for a,b in zip((-1,)+bar,bar+(k+s-1,)))
                     for bar in choose(range(k+s-1),k-1)],dtype=np.int64)

def gen(T,A):
    k=sum(map(len,T)); rel,B=lattice_rows(T,A)
    Z=['s%d'%j for j in range(len(B))]
    cmd=['(set-option :timeout 1800)','(set-logic QF_LIA)']
    cmd+=['(declare-const x%d Int)'%j for j in range(k+1)]
    cmd+=['(assert (= %s 0))'%zx(rel)]
    for z,r in zip(Z,B):
        cmd+=['(define-fun %s () Int %s)'%(z,zx(r)),'(assert (>= %s 1))'%z]
    X=[]; heights=[]
    def add(x):
        w=tuple(dot(r,x) for r in B)
        assert min(w)>0 and dot(rel,x)==0 and min(x[:k])>=1
        assert not any(all(a<=b for a,b in zip(u,w)) for u in heights)
        X.append(x); heights.append(w)
        terms=['(<= %s %d)'%(z,v-1) for z,v in zip(Z,w) if v>1]
        clause='(or '+' '.join(terms)+')' if terms else 'false'
        cmd.append('(assert '+clause+')')
        return not terms
    AA=np.asarray(A,dtype=np.int64); levels=[]
    for s in range(8):
        xx=shell(k,s); xx=xx[(xx@rel[:-1])%(-rel[-1])==0]
        zz=xx@AA.T; ok=np.all(zz>0,axis=1)
        for w in levels: ok &= ~np.all(zz>=w,axis=1)
        for a,w in zip(xx[ok],zz[ok]):
            x=tuple(map(int,a)); levels.append(w)
            if add(x+(dot(x,rel[:-1])//(-rel[-1]),)): return X,True
    # Fresh context for each coverage query. Validate every model over Z.
    # A finite cover may include redundant points: remove them after UNSAT.
    deadline=time.monotonic()+9
    while time.monotonic()<deadline:
        q=cfg(); c=mk(q); cf(q)
        try:
            ans=ev(c,('\n'.join(cmd)+'\n(check-sat)').encode()).decode().strip()
            if ans=='unsat':
                keep=[x for j,(x,w) in enumerate(zip(X,heights)) if not any(
                      i!=j and all(a<=b for a,b in zip(u,w)) for i,u in enumerate(heights))]
                return keep,True
            if ans=='unknown': break
            assert ans=='sat',ans
            text=ev(c,('(get-value ('+' '.join('x%d'%i for i in range(k+1))+'))').encode()).decode()
            pairs=re.findall(r'\(x(\d+)\s+(-?\d+|\(-\s+\d+\))\)',text); assert len(pairs)==k+1,text
            v={int(i):int(a) if '(' not in a else -int(a[3:-1]) for i,a in pairs}
            y=tuple(v[i] for i in range(k+1))
            if add(y): return [y],True
        finally: zf(c)
    return X,False

stats=Counter(); gens=Counter(); pending=[]; witness=None; done=0
for i,(k,T,ix,mult) in enumerate(todo):
    if time.monotonic()-start>266: break
    X,complete=gen(T,facets(ix))
    if complete:
        freq=Counter(LR(*triple(T,x)) for x in X); assert freq
        stats[k,min(freq)]+=mult
        for f,num in freq.items(): gens[k,f]+=mult*num
        if witness is None or min(freq)<witness[0]:
            f=min(freq); x=next(x for x in X if LR(*triple(T,x))==f)
            witness=(f,T,x[:-1],triple(T,x))
        for x in X:
            if LR(*triple(T,x))<=3:
                abc=triple(T,x)
                print("CANDIDATE",i,T,x[:-1],abc,"F(1),F(2)",LR(*abc),
                      LR(*(tuple(2*j for j in a) for a in abc)),flush=True)
    else: pending.append((i,T))
    done=i+1
    if done%40==0:
        print("processed",done,"elapsed",round(time.monotonic()-start,1),flush=True)
print("processed prefix",done,"of",len(todo),"unfinished in prefix",pending)
print("completed faces (gap count, attained minimum)",sorted(stats.items()))
print("minimal generators on completed faces (gap count, coefficient)",sorted(gens.items()))
print("attained minimum witness",witness)
```
