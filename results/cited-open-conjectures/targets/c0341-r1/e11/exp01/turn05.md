```python
from itertools import combinations, permutations, product
from fractions import Fraction as F
import ctypes, ctypes.util
import numpy as np
from scipy.optimize import linprog

# Cover the continuous relaxation, including 0 < K < 2, by mixing a
# correction layer with the empty layer according to the least cycle slack.
E=[e for e in combinations(range(6),2) if e[0]//2!=e[1]//2]
J={e:i for i,e in enumerate(E)}
K=[]; b=[]; bonus=[]; base=[]; bad=[]
I=np.eye(13,dtype=int)
def add(r,v,u,fac=False):
    if fac: base.append(len(K))
    K.append(r); b.append(v); bonus.append(u)
add(I[12],7,-2,True)
for i in range(12):
    add(I[i],2,0,True); add(I[12]-I[i],1,0,True)
for n in range(3,7):
    for C in permutations(range(6),n):
        if C[0]!=min(C) or C[1]>C[-1]: continue
        es=[tuple(sorted(e)) for e in zip(C,C[1:]+C[:1])]
        if any(e not in J for e in es): continue
        fac=sum(set(e)<=set(C) for e in E)==n
        for f in range(1,n+1,2):
            for Fset in combinations(es,f):
                r=(f-1)*I[12].copy()
                for e in es: r[J[e]]= -1 if e in Fset else 1
                if f==5: bad.append(len(K))
                add(r,0,2,fac)
K=np.array(K); b=np.array(b); B=np.array(bonus)-K[:,12]
idx={tuple(r):i for i,r in enumerate(K)}
acts=np.array([[idx[tuple(r[a])] for r in K]
    for p in permutations(range(6))
    if all(tuple(sorted((p[u],p[v]))) in J for u,v in E)
    for a in [[J[tuple(sorted((p[u],p[v])))] for u,v in E]+[12]]])
reps=[i for i in bad if i==min(acts[:,i])]
parts=[a for a in product(range(3),repeat=6) if a[0]==0 and
       all(a[j]<=1+max(a[:j]) for j in range(1,6))]
L=np.array([[2*int(a[u]!=a[v]) for u,v in E]+[2] for a in parts])
H=L@K.T
A0=np.column_stack((K[base],-b[base]))
W=np.column_stack((K,B))
lib=ctypes.util.find_library("z3")
print("SMT library",lib,"partitions",len(parts),flush=True)
if lib:
    Z=ctypes.CDLL(lib)
    def bind(n,rt,*at):
        f=getattr(Z,n); f.restype=rt; f.argtypes=list(at); return f
    ptr=ctypes.c_void_p
    mkcfg=bind("Z3_mk_config",ptr)
    mkctx=bind("Z3_mk_context",ptr,ptr)
    delcfg=bind("Z3_del_config",None,ptr); delctx=bind("Z3_del_context",None,ptr)
    ev=bind("Z3_eval_smtlib2_string",ctypes.c_char_p,ptr,ctypes.c_char_p)
def expr(row):
    terms=[]
    for j,c in enumerate(row):
        if c==1: terms.append("x%d"%j)
        elif c==-1: terms.append("(- x%d)"%j)
        elif c: terms.append("(* %d x%d)"%(c,j))
    return "(+ "+" ".join(terms)+")" if len(terms)>1 else terms[0] if terms else "0"
for i in reps:
    # lambda=(2-K_i(p,g))/2, s=1/lambda, Y=s*(p,g).  lambda=0 is
    # already covered by the empty layer since i is a least-slack cycle.
    A=np.vstack((A0,np.column_stack((K[bad]-K[i],np.zeros(len(bad),int))),
                 np.r_[np.zeros(13,int),1]))
    d=np.r_[np.zeros(len(A)-1,int),1]
    eq=np.array([np.r_[K[i],-2]])
    stab=acts[acts[:,i]==i]
    orbit=np.min(stab,axis=0)
    minima={}
    for j in set(orbit):
        res=linprog(W[j],A_ub=-A,b_ub=-d,A_eq=eq,b_eq=[-2],
                    bounds=(None,None),method="highs")
        assert res.success,res.message
        y=[(a,F(-float(v)).limit_denominator(10000)) for a,v in
           enumerate(res.ineqlin.marginals) if abs(v)>1e-10]
        h=F(float(res.eqlin.marginals[0])).limit_denominator(10000)
        assert all(v>=0 for _,v in y)
        assert all(sum(int(A[a,t])*v for a,v in y)+int(eq[0,t])*h==
                   int(W[j,t]) for t in range(14))
        minima[j]=sum(int(d[a])*v for a,v in y)-2*h
    lo=[minima[a] for a in orbit]
    lists=[[(j,int(v)) for j,v in enumerate(row) if v>lo[j]] for row in H]
    common=[parts[h] for h,c in enumerate(lists) if not c]
    print("orbit",i,"common partitions",common,"max/min remaining tests",
          max(map(len,lists)),min(map(len,lists)),flush=True)
    if common or not lib: continue
    cfg=mkcfg(); ctx=mkctx(cfg); delcfg(cfg)
    text=["(set-option :timeout 35000)","(set-logic QF_LRA)"]
    text += ["(declare-const x%d Real)"%j for j in range(14)]
    text += ["(assert (>= %s %d))"%(expr(r),v) for r,v in zip(A,d)]
    text += ["(assert (= %s (- 2)))"%expr(eq[0])]
    text += ["(define-fun y%d () Real %s)"%(j,expr(r)) for j,r in enumerate(W)]
    for tests in sorted(lists,key=len):
        text.append("(assert (or "+" ".join("(< y%d %d)"%(j,v) for j,v in tests)+"))")
    ans=ev(ctx,("\n".join(text)+"\n(check-sat)").encode()).decode().strip()
    print("uncovered by all interpolated partitions:",ans,flush=True)
    if ans=="sat":
        print(ev(ctx,("(get-value ("+" ".join("x%d"%j for j in range(14))+"))").encode()).decode(),flush=True)
    delctx(ctx)
```
