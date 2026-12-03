```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import Counter
import ctypes as ct, ctypes.util, numpy as np, random, time, re

def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    pos={p:k for k,p in enumerate(cells)}
    edges=[(pos.get((i-1,j),-1),pos.get((i,j+1),-1)) for i,j in cells]
    u=[0]*len(b); w=[-1]*(len(cells)+1)
    def dfs(k,lim):
        if k==len(cells): return 1
        up,rt=edges[k]; n=0
        for v in range(w[up]+1,w[rt]+1 if rt>=0 else len(b)):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; w[k]=v; n+=dfs(k+1,lim-n); u[v]-=1
            if n==lim: break
        return n
    return dfs(0,cap)
def bits(t): return tuple((m>>j)&1 for m in t for j in range(6))
def abc(g):
    a,b,c=[tuple(sum(g[i+j:i+6]) for j in range(7)) for i in (0,6,12)]
    q,r=divmod(sum(a+b+c),7)
    return None if r else (a,b,tuple(q-x for x in c[::-1]))
def rev(m): return int(f"{m:06b}"[::-1],2)
def loss(m):
    u=[0]+[j+1 for j in range(6) if m>>j&1]+[7]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(u,u[1:]))
S=set(); P=[]
for t in CR(range(1,64),3):
    if t>tuple(sorted(map(rev,t))): continue
    d=15-sum(map(loss,t))
    if 7<=d<=13: P.append((d,t))
    x=abc(bits(t))
    if x is not None and lr(*x)==4:
        S.update(permutations(t)); S.update(permutations(map(rev,t)))
S=np.array(sorted(S)); G=((S[:,:,None]>>np.arange(6))&1).reshape(-1,18)
H=[]
for r in range(1,7):
    sub=list(C(range(7),r))
    sh={u:tuple((v-i) for i,v in reversed(list(enumerate(u)))) for u in sub}
    val={u:tuple(7*sum(v<j for v in u)-r*j for j in range(1,7)) for u in sub}
    H.append(np.array([val[i]+val[j]+val[tuple(6-v for v in k[::-1])]
                       for i in sub for j in sub for k in sub
                       if sum(sh[k])==sum(sh[i])+sum(sh[j]) and lr(sh[i],sh[j],sh[k],2)==1]))
def bind(lib,name,ret,*args):
    f=getattr(lib,name); f.restype=ret; f.argtypes=args; return f
p=ct.c_void_p; i=ct.c_int; st=ct.c_char_p
lib=ct.CDLL(ctypes.util.find_library("isl"))
def ib(name,ret,*args): return bind(lib,"isl_"+name,ret,*args)
ctx=ib("ctx_alloc",p)()
read=ib("basic_set_read_from_str",p,p,st); red=ib("basic_set_remove_redundancies",p,p)
detect=ib("basic_set_detect_equalities",p,p); eq=ib("basic_set_equalities_matrix",p,p,i,i,i,i)
ineq=ib("basic_set_inequalities_matrix",p,p,i,i,i,i); nr=ib("mat_rows",i,p)
elem=ib("mat_get_element_val",p,p,i,i); num=ib("val_get_num_si",ct.c_long,p)
vf=ib("val_free",p,p); mf=ib("mat_free",p,p); bf=ib("basic_set_free",p,p)
def facets(t):
    ids=np.flatnonzero(bits(t)); k=len(ids); rows=list(np.eye(k,dtype=int))
    for hh in H:
        A=hh[:,ids]
        if np.any(~A.any(axis=1)): return None
        A=np.unique(A[np.any(A<0,axis=1)],axis=0)
        A=A[np.argsort(A.sum(axis=1),kind="stable")]
        keep=np.empty_like(A); m=0
        for row in A:
            if m and np.any(np.all(keep[:m]<=row,axis=1)): continue
            keep[m]=row; m+=1
        rows.extend(keep[:m])
    A=np.array(rows); A=np.unique(A//np.gcd.reduce(abs(A),axis=1)[:,None],axis=0)
    names=["x%d"%j for j in range(k)]
    forms=["".join("%+d*%s"%(v,n) for v,n in zip(row,names) if v).lstrip("+")+">=0" for row in A]
    b=read(ctx,("{ ["+",".join(names)+"] : "+" and ".join(forms)+" }").encode())
    assert b
    b=red(detect(b)); assert b
    e=eq(b,0,1,3,4); bad=nr(e)>0; mf(e)
    if bad: bf(b); return None
    h=ineq(b,0,1,3,4); F=[]
    for z in range(nr(h)):
        rr=[]
        for j in range(k+1):
            v=elem(h,z,j); rr.append(num(v)); vf(v)
        assert rr[0]==0
        F.append(rr[1:])
    mf(h); bf(b); F=np.array(F)
    F=F//np.gcd.reduce(abs(F),axis=1)[:,None]
    assert set(map(tuple,F))<=set(map(tuple,A))
    return F

zl=ct.CDLL(ctypes.util.find_library("z3"))
cfg=bind(zl,"Z3_mk_config",p); mk=bind(zl,"Z3_mk_context",p,p)
ev=bind(zl,"Z3_eval_smtlib2_string",st,p,st)
de=bind(zl,"Z3_del_context",None,p); dc=bind(zl,"Z3_del_config",None,p)
def test(t,F,budget=6):
    ids=np.flatnonzero(bits(t)); J=ids%6+1
    s=G[np.all((S & np.array(t))==S,axis=1)][:,ids]
    step=np.where(np.any(np.all((F[None,:,:]-np.arange(7)[:,None,None]*J)%7==0,axis=2),axis=0),7,1)
    h=s@F.T
    assert np.all(h>=0) and np.all(h%step==0)
    D=h//step
    if np.any(np.all(D<=1,axis=1)): return "universal",0,None
    names=["x%d"%j for j in range(len(ids))]
    def form(row):
        return "(+ "+" ".join("(* %s %s)"%(str(int(v)) if v>=0 else "(- %d)"%-v,n)
                               for v,n in zip(row,names) if v)+" 0)"
    cmds=["(set-option :timeout 2000)","(set-logic QF_LIA)"]+["(declare-const %s Int)"%n for n in names]
    cmds+=["(assert (= (mod %s 7) 0))"%form(J)]
    for j,row in enumerate(F):
        cmds+=["(define-fun f%d () Int %s)"%(j,form(row)),"(assert (>= f%d %d))"%(j,step[j])]
    def block(row):
        L=np.flatnonzero(row>step)
        return "(assert (or false "+" ".join("(< f%d %d)"%(j,row[j]) for j in L)+"))"
    cmds.extend(block(row) for row in h)
    conf=cfg(); c=mk(conf); dc(conf)
    def run(txt): return ev(c,txt.encode()).decode().strip()
    try:
        assert not run("\n".join(cmds))
        for it in range(budget+1):
            res=run("(check-sat)")
            if res!="sat": return res,it,None
            def model():
                raw=run("(get-value ("+" ".join(names)+"))")
                m=np.array([int(y) for y in re.findall(r"\(x\d+ (\d+)\)",raw)],dtype=int)
                assert len(m)==len(ids) and np.all(m>=1) and np.all(F@m>=step) and J@m%7==0
                return m
            m=model(); lo=len(m); hi=sum(m)
            while lo<hi:
                mid=(lo+hi)//2
                r=run("(push)(assert (<= (+ "+" ".join(names)+") %d))(check-sat)"%mid)
                if r=="sat": m=model(); hi=sum(m)
                run("(pop)")
                if r=="unsat": lo=mid+1
                if r=="unknown": break
            full=np.zeros(18,dtype=int); full[ids]=m
            x=abc(tuple(map(int,full)))
            n=lr(*x)
            if n<4: return "small",it,(x,n)
            if it==budget: return "pending",it,tuple(m.tolist())
            assert not run(block(F@m))
    finally: de(c)

rng=random.Random(763)
samples=sorted(P,key=lambda z:(sum(bits(z[1])),z))[:8]+[
    rng.choice([z for z in P if z[0]==d]) for d in range(7,14) for _ in range(2)]
print("patterns",len(P),"binary four-hive seeds",len(S),flush=True)
for d,t in samples:
    start=time.monotonic(); F=facets(t)
    if F is None: print(d,t,"no strict point",flush=True); continue
    print(d,t,"facets",len(F),test(t,F),"sec",round(time.monotonic()-start,2),flush=True)
```
