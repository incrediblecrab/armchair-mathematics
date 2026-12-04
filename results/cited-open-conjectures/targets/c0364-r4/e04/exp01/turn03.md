```python
import ctypes as C, ctypes.util, itertools as it, time
from collections import Counter
import numpy as np

def lr(a,b,c,cap=4):
    n=len(c)
    if sum(a)+sum(b)!=sum(c) or any(u>v for u,v in zip(a,c)): return 0
    cells=[(r,j) for r in range(n) for j in range(c[r]-1,a[r]-1,-1)]
    grid=[[0]*v for v in c]; used=[0]*n
    def visit(k,left):
        if k==len(cells): return 1
        r,j=cells[k]; s=0
        lo=grid[r-1][j] if r else 0
        hi=grid[r][j+1] if j+1<c[r] else r+1
        for v in range(lo,hi):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; grid[r][j]=v+1
            s+=visit(k+1,left-s); used[v]-=1
            if s==left: break
        return s
    return visit(0,cap)

def horn():
    rows=set()
    for r in range(1,6):
        ss=list(it.combinations(range(6),r))
        tau={i:tuple(x-j for j,x in reversed(list(enumerate(i)))) for i in ss}
        co={i:tuple(6*sum(x<=k for x in i)-r*(k+1) for k in range(5)) for i in ss}
        for i,j,k in it.product(ss,repeat=3):
            if lr(tau[i],tau[j],tau[k],2)==1:
                rows.add(co[i]+co[j]+co[tuple(5-x for x in k[::-1])])
    return np.array(sorted(rows),dtype=np.int32)

def parts(x):
    p=[tuple(sum(z[i:]) for i in range(6)) for z in [x[:5],x[5:10],x[10:]]]
    total=sum(map(sum,p)); assert total%6==0
    return p[0],p[1],tuple(total//6-a for a in p[2][::-1])

def loss(m):
    s=t=0
    for i in range(5):
        t=0 if m>>i&1 else t+1
        s+=t
    return s
def rev(m): return int(f'{m:05b}'[::-1],2)
def faces(d):
    return [f for f in it.combinations_with_replacement(range(32),3)
            if sum(map(loss,f))==10-d and f<=tuple(sorted(map(rev,f)))]

def form(row):
    terms=[]
    for j,k in enumerate(row):
        if k==1: terms.append(f"x{j}")
        elif k==-1: terms.append(f"(- x{j})")
        elif k: terms.append(f"(* {int(k)} x{j})")
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"

Z=C.CDLL(ctypes.util.find_library("z3"))
def zfn(name,result,*args):
    f=getattr(Z,"Z3_"+name); f.restype=result; f.argtypes=list(args); return f
ptr=C.c_void_p
mkcfg=zfn("mk_config",ptr); delcfg=zfn("del_config",None,ptr)
mkctx=zfn("mk_context",ptr,ptr); delctx=zfn("del_context",None,ptr)
ev=zfn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def solve(script):
    cfg=mkcfg(); ctx=mkctx(cfg); delcfg(cfg)
    try: return ev(ctx,script.encode()).decode().strip()
    finally: delctx(ctx)

H=horn(); assert len(H)==521
wt=np.array([1,2,3,4,5]*3,dtype=np.int32)
pool=[]
for m in range(1,1<<15):
    x=np.array([(m>>j)&1 for j in range(15)],dtype=np.int32)
    if wt@x%6: continue
    h=H@x
    if h.min()<0: continue
    assert np.all(h%6==0)
    if lr(*parts(x.tolist()))==4: pool.append((m,h))
print("binary four-tableau seeds:",len(pool),flush=True)

def clauses(f):
    fm=f[0]+32*f[1]+1024*f[2]
    ii=[j for j in range(15) if fm>>j&1]
    R,idx=np.unique(H[:,ii],axis=0,return_index=True)
    # A nonnegative restricted row can never obstruct translating a binary seed.
    mixed=np.min(R,axis=1)<0
    dd={}
    for m,h in pool:
        if m & ~fm: continue
        v=h[idx]; jj=np.flatnonzero(mixed & (v>=12))
        cl=tuple((int(j),int(v[j])-6) for j in jj)
        dd.setdefault(cl,m)
    return R,sorted(dd.items(),key=lambda z:(len(z[0]),sum(k for j,k in z[0]),z[1]))

def test(R,cc,ms):
    p=[f"(set-option :timeout {ms})","(set-logic QF_LRA)"]
    for j in range(R.shape[1]):
        p+=[f"(declare-const x{j} Real)",f"(assert (>= x{j} 1))"]
    for j,row in enumerate(R):
        h=form(row)
        if min(row)>=0 and sum(row)>=6: continue
        p+=[f"(define-fun h{j} () Real {h})",f"(assert (>= h{j} 6))"]
    for cl,m in cc:
        if not cl: return "unsat"
        terms=[f"(<= h{j} {t})" for j,t in cl]
        p.append("(assert "+(terms[0] if len(terms)==1 else "(or "+" ".join(terms)+")")+")")
    return solve("\n".join(p)+"\n(check-sat)")

start=time.monotonic()
for d in range(6,11):
    stat=Counter(); ex={}; done=[]
    for f in faces(d):
        if time.monotonic()-start>252: break
        R,cc=clauses(f)
        v=test(R,cc[:80],450) if cc else "no seeds"
        stat[v]+=1
        if v=="unsat": done.append(f)
        if v not in ex: ex[v]=(f,len(cc),[len(cl) for cl,_ in cc[:5]])
    print("d",d,"results",dict(stat),"examples",ex,"certified face masks",done,flush=True)
```
