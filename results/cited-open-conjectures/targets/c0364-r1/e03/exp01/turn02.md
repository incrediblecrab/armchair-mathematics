```python
from pathlib import Path
src = r'''
from itertools import combinations, combinations_with_replacement
from functools import lru_cache, reduce
from collections import Counter
from math import gcd, comb
import ctypes as C, ctypes.util as CU, re, time
import numpy as np

def bind(lib,name,result,*args):
    f=getattr(lib,name)
    f.restype=result
    f.argtypes=list(args)
    return f
P=C.c_void_p
I=C.c_int
S=C.c_char_p
isl=C.CDLL(CU.find_library("isl"))
ctx=bind(isl,"isl_ctx_alloc",P)()
iread=bind(isl,"isl_basic_set_read_from_str",P,P,S)
ired=bind(isl,"isl_basic_set_remove_redundancies",P,P)
imat=bind(isl,"isl_basic_set_inequalities_matrix",P,P,I,I,I,I,I)
nrow=bind(isl,"isl_mat_rows",I,P)
ncol=bind(isl,"isl_mat_cols",I,P)
ival=bind(isl,"isl_mat_get_element_val",P,P,I,I)
inum=bind(isl,"isl_val_get_num_si",C.c_long,P)
vfree=bind(isl,"isl_val_free",P,P)
mfree=bind(isl,"isl_mat_free",P,P)
bfree=bind(isl,"isl_basic_set_free",P,P)
ieq=bind(isl,"isl_basic_set_n_equality",I,P)

def primitive(a):
    g=reduce(gcd,a,0)
    return tuple(i//(g or 1) for i in a)

def facets(rows):
    rows=sorted(set(map(primitive,rows))-{(0,)*len(rows[0])})
    k=len(rows[0])
    names=['x%d'%i for i in range(k)]
    expr=[' + '.join('%d*%s'%(a,x) for a,x in zip(r,names) if a) for r in rows]
    text='{ rat: ['+','.join(names)+'] : '+' and '.join('('+e+')>=0' for e in expr)+' }'
    b=iread(ctx,text.encode())
    if not b: raise ValueError(text[:300])
    b=ired(b)
    if not b or ieq(b): raise ValueError("not full-dimensional in supplied coordinates")
    mat=imat(b,0,1,2,3,4)
    assert ncol(mat)==k+1
    out=[]
    for i in range(nrow(mat)):
        row=[]
        for j in range(k+1):
            v=ival(mat,i,j)
            row.append(inum(v)); vfree(v)
        assert row[0]==0
        out.append(primitive(row[1:]))
    mfree(mat); bfree(b)
    return sorted(set(out))

@lru_cache(None)
def lr(lam,mu,nu):
    n=len(nu)
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)):
        return 0
    @lru_cache(None)
    def row(i,used,prev):
        if i==n: return int(used==mu)
        width=nu[i]-lam[i]
        gap=lam[i-1]-lam[i] if i else width
        cnt=[0]*n
        def letters(j,left,upper):
            if j>i:
                if left: return 0
                return row(i+1,tuple(u+v for u,v in zip(used,cnt)),tuple(cnt))
            hi=min(left,mu[j]-used[j],upper-(width-left))
            if j: hi=min(hi,used[j-1]-used[j])
            lo=left if j==i else 0
            ans=0
            for cnt[j] in range(lo,hi+1):
                ans+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0
            return ans
        return letters(0,width,gap)
    return row(0,(0,)*n,(0,)*n)

@lru_cache(None)
def horn(n=6):
    rows=[]
    for r in range(1,n):
        ss=list(combinations(range(n),r))
        ps={J:tuple(j-i for i,j in reversed(list(enumerate(J)))) for J in ss}
        for A in ss:
            for B in ss:
                for D in ss:
                    if lr(ps[A],ps[B],ps[D])==1:
                        W=tuple(n-1-k for k in D)
                        rows.append(tuple(n*sum(i<h for i in J)-r*h
                                          for J in (A,B,W) for h in range(1,n)))
    assert n!=6 or len(rows)==521
    return rows

def wall(T):
    ix=[5*a+h-1 for a,J in enumerate(T) for h in J]
    k=len(ix)
    return facets([tuple(row[i] for i in ix) for row in horn()]
                  +[tuple(int(i==j) for j in range(k)) for i in range(k)])

def triple(T,x):
    it=iter(x)
    a,b,c=[tuple(sum(v for h,v in hv if h>i) for i in range(6))
           for hv in [[(h,next(it)) for h in J] for J in T]]
    t,r=divmod(sum(a+b+c),6)
    assert not r
    return a,b,tuple(t-z for z in reversed(c))

def shells(k,m):
    if k==1:
        yield (m+1,)
    else:
        for i in range(m+1):
            for x in shells(k-1,m-i): yield (i+1,)+x

def small_generators(T,A,excess):
    h=np.array(sum(T,()),dtype=np.int64)
    A=np.array(A,dtype=np.int64)
    GS=[]; X=[]
    for s in range(excess+1):
        xx=np.array(list(shells(len(h),s)),dtype=np.int64)
        xx=xx[(xx@h)%6==0]
        zz=xx@A.T
        ok=np.all(zz>0,axis=1)
        for g in GS: ok &= ~np.all(zz>=g,axis=1)
        # Within one shell dominance is equality, since all gaps are nonnegative on G.
        for x,z in zip(xx[ok],zz[ok]):
            X.append(tuple(map(int,x))); GS.append(z)
    return X

z3=C.CDLL(CU.find_library("z3"))
zcfg=bind(z3,"Z3_mk_config",P)
zctx=bind(z3,"Z3_mk_context",P,P)
zdel=bind(z3,"Z3_del_context",None,P)
zdf=bind(z3,"Z3_del_config",None,P)
zeval=bind(z3,"Z3_eval_smtlib2_string",S,P,S)
def form(r,names):
    terms=[v if a==1 else '(* %d %s)'%(a,v) if a>0 else '(* (- %d) %s)'%(-a,v)
           for a,v in zip(r,names) if a]
    return terms[0] if len(terms)==1 else '(+ '+ ' '.join(terms)+')'
def coverage(T,A,X,timeout=10000):
    names=['x%d'%i for i in range(sum(map(len,T)))]
    zs=['s%d'%i for i in range(len(A))]
    script=['(set-option :timeout %d)'%timeout]
    script+=['(declare-const %s Int)'%v for v in names]
    script+=['(assert (= (mod %s 6) 0))'%form(sum(T,()),names)]
    for v,r in zip(zs,A):
        script+=['(define-fun %s () Int %s)'%(v,form(r,names)), '(assert (>= %s 1))'%v]
    for x in X:
        test=['(< %s %d)'%(v,b) for v,r in zip(zs,A)
              if (b:=sum(i*j for i,j in zip(r,x)))>1]
        script+=['(assert '+('(or '+' '.join(test)+')' if test else 'false')+')']
    cfg=zcfg(); c=zctx(cfg); zdf(cfg)
    try:
        res=zeval(c,('\n'.join(script)+'\n(check-sat)').encode()).decode().strip()
        if res=='sat':
            res+=' '+zeval(c,('(get-value ('+' '.join(names)+'))').encode()).decode().strip().replace('\n',' ')
        return res
    finally: zdel(c)
'''
Path("rank6_face_experiment.py").write_text(src)
exec(src)
patterns=[((2,4),(1,2,4),(2,4,5)),((2,4),(2,3,4),(2,3,4)),
          ((2,4),(1,2,4),(1,2,4))]
for T in patterns:
    start=time.monotonic()
    A=wall(T)
    X=small_generators(T,A,7)
    freq=Counter(lr(*triple(T,x)) for x in X)
    print("T",T,"facets",len(A),"minimal through excess 7",len(X),
          "LR histogram",sorted(freq.items()),"unbounded uncovered?",coverage(T,A,X,12000),
          "seconds",round(time.monotonic()-start,2),flush=True)
    lo=min(freq)
    x=next(x for x in X if lr(*triple(T,x))==lo)
    print("smallest coefficient witness",x,triple(T,x),lo,flush=True)
```
