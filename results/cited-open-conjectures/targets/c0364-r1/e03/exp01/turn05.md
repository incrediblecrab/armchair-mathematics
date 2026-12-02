```python
import ctypes as C, ctypes.util as U, time, re
from itertools import combinations, combinations_with_replacement
from functools import reduce, lru_cache
from collections import Counter
from math import gcd, comb
import numpy as np

P,I,S=C.c_void_p,C.c_int,C.c_char_p
def fn(lib,name,ret,*args):
    f=getattr(lib,name); f.restype=ret; f.argtypes=list(args); return f
isl=C.CDLL(U.find_library("isl"))
def ib(name,ret,*a): return fn(isl,"isl_"+name,ret,*a)
ctx=ib("ctx_alloc",P)()
br=ib("basic_set_read_from_str",P,P,S); red=ib("basic_set_remove_redundancies",P,P)
dm=ib("basic_set_detect_equalities",P,P); neq=ib("basic_set_n_equality",I,P)
mat=ib("basic_set_inequalities_matrix",P,P,I,I,I,I,I)
nr=ib("mat_rows",I,P); nc=ib("mat_cols",I,P)
val=ib("mat_get_element_val",P,P,I,I); num=ib("val_get_num_si",C.c_long,P)
vf=ib("val_free",P,P); mf=ib("mat_free",P,P); bf=ib("basic_set_free",P,P)
sr=ib("set_read_from_str",P,P,S); lex=ib("set_lexmin",P,P)
sample=ib("set_sample_point",P,P); void=ib("point_is_void",I,P)
coord=ib("point_get_coordinate_val",P,P,I,I); pf=ib("point_free",P,P)
z3=C.CDLL(U.find_library("z3"))
cfg=fn(z3,"Z3_mk_config",P); zctx=fn(z3,"Z3_mk_context",P,P)
zf=fn(z3,"Z3_del_context",None,P); cf=fn(z3,"Z3_del_config",None,P)
ev=fn(z3,"Z3_eval_smtlib2_string",S,P,S)
def iv(v):
    a=num(v); vf(v); return a
def gg(r): return reduce(gcd,r,0)
def prim(r):
    g=gg(r) or 1
    return tuple(a//g for a in r)
def ex(r):
    return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'
def zx(r):
    terms=['x%d'%i if a==1 else '(- x%d)'%i if a==-1 else
           '(* %d x%d)'%(a,i) if a>0 else '(* (- %d) x%d)'%(-a,i)
           for i,a in enumerate(r) if a]
    return terms[0] if len(terms)==1 else '(+ '+' '.join(terms)+')'
def lp_names(k): return ','.join('x%d'%i for i in range(k))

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
                if left: return 0
                return row(i+1,tuple(u+v for u,v in zip(used,cnt)),tuple(cnt))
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
    def pt(J): return tuple(j-i for i,j in reversed(list(enumerate(J))))
    for A in ss:
        for B in ss:
            for D in ss:
                if LR(pt(A),pt(B),pt(D))==1:
                    horn.append(tuple(6*sum(i<h for i in Q)-r*h
                                      for Q in (A,B,tuple(5-j for j in D)) for h in range(1,6)))
assert len(horn)==521

def facets(T):
    ix=[5*a+h-1 for a,J in enumerate(T) for h in J]; k=len(ix)
    H={prim(tuple(r[j] for j in ix)) for r in horn}
    if (0,)*k in H: return None
    H.update(tuple(int(i==j) for j in range(k)) for i in range(k))
    b=br(ctx,('{ rat: ['+lp_names(k)+'] : '+' and '.join(ex(r)+'>=0' for r in H)+' }').encode())
    assert b
    b=red(dm(b)); assert b
    if neq(b):
        bf(b); return None
    m=mat(b,0,1,2,3,4)
    A=[]
    for i in range(nr(m)):
        assert iv(val(m,i,0))==0
        A.append(prim([iv(val(m,i,j)) for j in range(1,k+1)]))
    mf(m); bf(b)
    return sorted(set(A))

def triple(T,x):
    it=iter(x)
    a,b,c=[tuple(sum(v for h,v in hv if i<h) for i in range(6))
           for hv in [[(h,next(it)) for h in J] for J in T]]
    t,r=divmod(sum(a+b+c),6); assert not r
    return a,b,tuple(t-z for z in reversed(c))
def dot(r,x): return sum(i*j for i,j in zip(r,x))

def lattice_rows(T,A):
    h=sum(T,()); g=reduce(gcd,h,6); h=tuple(v//g for v in h); n=6//g
    B=[]
    for r in A:
        # x_k = h.x/n. Write the primitive lattice height using integer
        # coefficients even before passing the expression to the solver.
        step=gg([n*a for a in r]+[h[i]*r[j]-h[j]*r[i] for j in range(len(r)) for i in range(j)])
        assert n%step==0
        valid=[c for c in range(-step,step+1) if all((a-c*v)%step==0 for a,v in zip(r,h))]
        opts=[tuple((a-c*v)//step for a,v in zip(r,h))+(c*n//step,) for c in valid]
        B.append(min(opts,key=lambda s:sum(map(abs,s))))
    return h+(-n,),B

def minpoint(B,rel,hi):
    k=len(rel)-1
    cs=[ex(rel)+'=0','d='+ex((1,)*k)]
    for r,u in zip(B,hi): cs.extend([ex(r)+'>=1',ex(r)+'<=%d'%u])
    text='{ [d,'+lp_names(k+1)+'] : '+' and '.join(cs)+' }'
    q=sr(ctx,text.encode()); assert q
    p=sample(lex(q)); assert p and void(p)==0
    x=tuple(iv(coord(p,3,j+1)) for j in range(k+1)); pf(p); return x

def gen(T,A,seconds):
    deadline=time.monotonic()+seconds
    rel,B=lattice_rows(T,A); k=len(rel)-1; X=[]; W=[]
    names=['x%d'%i for i in range(k+1)]; Z=['s%d'%i for i in range(len(B))]
    cmd=['(set-option :timeout 3500)','(set-logic QF_LIA)']
    cmd+=['(declare-const %s Int)'%v for v in names]
    cmd+=['(assert (= %s 0))'%zx(rel)]
    for z,r in zip(Z,B):
        cmd+=['(define-fun %s () Int %s)'%(z,zx(r)),'(assert (>= %s 1))'%z]
    def add(x):
        w=[dot(r,x) for r in B]; assert min(w)>0 and dot(rel,x)==0
        assert not any(all(a<=b for a,b in zip(u,w)) for u in W)
        X.append(x); W.append(w)
        terms=['(<= %s %d)'%(z,v-1) for z,v in zip(Z,w) if v>1]
        clause='(or '+' '.join(terms)+')' if terms else 'false'
        cmd.append('(assert '+clause+')')
        return not terms
    # In ascending total gap, so every retained seed is globally minimal.
    AA=np.array(A,dtype=np.int64)
    for s in range(7):
        xx=[]
        for bar in combinations(range(k+s-1),k-1):
            ends=(-1,)+bar+(k+s-1,)
            xx.append(tuple(b-a for a,b in zip(ends,ends[1:])))
        xx=np.asarray(xx,dtype=np.int64)
        xx=xx[(xx@np.asarray(rel[:-1]))%(-rel[-1])==0]
        if len(xx)==0: continue
        zz=xx@AA.T; ok=np.all(zz>0,axis=1)
        for x in X: ok &= ~np.all(zz>=AA@np.array(x[:-1]),axis=1)
        for a in xx[ok]:
            x=tuple(map(int,a)); x+=(dot(x,rel[:-1])//(-rel[-1]),)
            if add(x): return X,'complete'
    q=cfg(); c=zctx(q); cf(q)
    try:
        sent=0
        while time.monotonic()<deadline:
            ans=ev(c,('\n'.join(cmd[sent:])+'\n(check-sat)').encode()).decode().strip(); sent=len(cmd)
            if ans=='unsat': return X,'complete'
            if ans=='unknown': return X,'timeout'
            assert ans=='sat',ans
            text=ev(c,('(get-value ('+' '.join(names)+'))').encode()).decode()
            pairs=re.findall(r'\(x(\d+)\s+(-?\d+|\(-\s+\d+\))\)',text)
            assert len(pairs)==k+1,text
            v={int(i):int(a) if '(' not in a else -int(a[3:-1]) for i,a in pairs}
            y=tuple(v[i] for i in range(k+1))
            x=minpoint(B,rel,[dot(r,y) for r in B])
            if add(x): return X,'complete'
        return X,'timeout'
    finally: zf(c)

masks=[S for k in range(1,6) for S in combinations(range(1,6),k)]
def cost(s):
    e=(0,)+s+(6,)
    return sum(comb(b-a,2) for a,b in zip(e,e[1:]))
todo=[]
for T in combinations_with_replacement(masks,3):
    d=10-sum(map(cost,T)); k=sum(map(len,T))
    if not ((d,k)==(3,8) or (d,k)==(4,9)): continue
    dual=tuple(sorted((tuple(sorted(6-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T<=dual: todo.append((d,T,1+(T!=dual)))
start=time.monotonic(); stats=Counter()
for d,T,mult in sorted(todo):
    if time.monotonic()-start>235:
        print("overall budget reached before",d,T); break
    A=facets(T)
    if A is None:
        stats[d,'forced Horn',0]+=mult
        continue
    X,status=gen(T,A,12)
    freq=Counter(LR(*triple(T,x)) for x in X)
    print(d,T,"dual multiplicity",mult,"facets",len(A),status,"generator coefficients",sorted(freq.items()),flush=True)
    stats[d,status,min(freq) if freq else 0]+=mult
    for x in X:
        if LR(*triple(T,x))==3: print("CANDIDATE",triple(T,x),flush=True)
print("summary (nominal d,status,minimum), up to permutations:",sorted(stats.items()))
```
