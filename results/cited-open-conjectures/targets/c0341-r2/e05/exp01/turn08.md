```python
import ctypes as ct, ctypes.util, itertools, math, re, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack, vstack

E=[(i,(i+1)%5) for i in range(5)]+[(i,a) for a in (5,6) for i in range(5)]
ei={tuple(sorted(e)):i for i,e in enumerate(E)}
Cs=set()
for h in range(3,8):
    for S in itertools.combinations(range(7),h):
        for p in itertools.permutations(S[1:]):
            if p[0]>p[-1]:continue
            t=(S[0],)+p
            es=[tuple(sorted((t[j-1],t[j]))) for j in range(h)]
            if all(e in ei for e in es):Cs.add(sum(1<<ei[e] for e in es))
assert len(Cs)==151
perms=[]
for a,d,s in itertools.product(range(5),(-1,1),(0,1)):
    f=[(a+d*i)%5 for i in range(5)]+[5+s,6-s]
    perms.append([ei[tuple(sorted((f[u],f[v])))] for u,v in E])
def move(m,p):
    return sum(1<<p[i] for i in range(15) if m>>i&1)
reps=[];seen=set()
for o in range(32767,-1,-1):
    if o in seen:continue
    orbit={move(o,p) for p in perms};seen.update(orbit)
    reps.append((o,len(orbit)))
assert len(reps)==1884 and len(seen)==32768
M=np.arange(128,dtype=int)
V=np.array([(M>>v)&1 for v in range(7)])
D=np.array([V[u]^V[v] for u,v in E])
eq=2*V-1

z=ct.CDLL(ctypes.util.find_library("z3"));P=ct.c_void_p
def bind(n,r,*a):
    f=getattr(z,n);f.argtypes=list(a);f.restype=r;return f
cfgnew=bind("Z3_mk_config",P);ctxnew=bind("Z3_mk_context",P,P)
ctxdel=bind("Z3_del_context",None,P);cfgdel=bind("Z3_del_config",None,P)
ev=bind("Z3_eval_smtlib2_string",ct.c_char_p,P,ct.c_char_p)

def cover(o):
    odd=np.array([(o>>i)&1 for i in range(15)])
    base=2-odd
    cs=sorted(c for c in Cs if (o&c).bit_count()%2)
    if all((c&o).bit_count()<=3 for c in cs):
        return "covered",0,1
    C=np.array([[(c>>i)&1 for i in range(15)] for c in cs],dtype=int)
    B=np.where(odd[:,None],1-D,D)
    F=np.vstack((np.ones(128,dtype=int),B,C@B-1))
    m=len(F)
    O=np.r_[1,base,C@base-1]
    lower=np.r_[4,np.zeros(15,dtype=int),(3-C@base)//2]
    floor=O+2*lower
    nms=["k"]+[f"a{i}" for i in range(15)]+[f"t{i}" for i in range(len(cs))]
    cmd0=["(set-logic QF_LIA)","(set-option :timeout 3500)"]
    for s,lo in zip(nms[:16],lower):
        cmd0.extend([f"(declare-const {s} Int)",f"(assert (>= {s} {lo}))"])
    for j,c in enumerate(cs):
        su="(+ "+" ".join(f"a{i}" for i in range(15) if c>>i&1)+")"
        cmd0.extend([f"(define-fun t{j} () Int (- {su} k))",
                     f"(assert (>= t{j} {lower[16+j]}))"])
    stab=[]
    for p in perms:
        if move(o,p)!=o:continue
        row=[0]+[1+i for i in p]+[16+cs.index(move(c,p)) for c in cs]
        stab.append(np.argsort(row))
    cfg=cfgnew();ctx=ctxnew(cfg)
    def cmd(s):return ev(ctx,s.encode()).decode().strip()
    def exclude(Y,den):
        prof=np.array([-((int(off)*den-int(y))//(2*den)) for y,off in zip(Y,O)])
        strings=set()
        for p in stab:
            bad=[f"(< {nms[i]} {int(v)})" for i,v in enumerate(prof[p]) if v>lower[i]]
            strings.add("(assert "+("(or "+" ".join(bad)+")" if bad else "false")+")")
        assert cmd("\n".join(sorted(strings)))==""
    try:
        assert cmd("\n".join(cmd0))==""
        exclude(F[:,0],1)
        maxden=1
        for j in range(160):
            ans=cmd("(check-sat)")
            if ans=="unsat":return "covered",j,maxden
            if ans!="sat":return ans,j,maxden
            model=cmd("(get-value ("+" ".join(nms[:16])+"))")
            vals={s:int(x) for s,x in re.findall(r"\((k|a\d+) (\d+)\)",model)}
            k=vals["k"];q=2*k+1
            L=base+2*np.array([vals[f"a{i}"] for i in range(15)])
            caps=np.r_[q,L,C@L-q]
            if j==0:
                Fs=csr_matrix(F)
                A=vstack([hstack([Fs,csr_matrix((m,m))]),hstack([Fs,-eye(m)])],format="csr")
                Ae=hstack([csr_matrix(eq),csr_matrix((7,m))],format="csr")
                obj=np.r_[np.full(128,0.0001),1.,np.full(15,3.),np.ones(len(cs))]
            res=linprog(obj,A_ub=A,b_ub=np.r_[caps,floor],A_eq=Ae,
                        b_eq=-np.ones(7),method="highs-ds")
            if not res.success:return "LP residual",j,(k,L.tolist(),res.status)
            ix=np.flatnonzero(res.x[:128]>0)
            xs=[Fraction(float(res.x[i])).limit_denominator(100000) for i in ix]
            den=math.lcm(*(x.denominator for x in xs))
            X=np.array([int(x*den) for x in xs],dtype=object)
            Y=F[:,ix]@X
            assert min(X)>=0 and all(eq[:,ix]@X==-den)
            assert all(Y<=caps.astype(object)*den)
            exclude(Y,den);maxden=max(maxden,den)
        return "seed limit",160,maxden
    finally:
        ctxdel(ctx);cfgdel(cfg)

# A certified seed of mass h and costs H extends whenever q>=h, L>=H,
# L(C)-q>=H(C)-h. Indeed, divide the residual edge capacities by q-h:
# every signed odd cycle is covered. Integrality on the planar 1/2-length
# template gives a convex combination of conflict masks dominated by these
# capacities. Each mask adds complementary branch columns of equal mass.
# Z3 excludes only such certified profiles; k is not capped.
start=0
stats=Counter();unresolved=[];covered=seeds=0;maxden=maxseeds=0
t=time.monotonic()
for j in range(start,len(reps)):
    o,mult=reps[j]
    status,n,extra=cover(o);stats[status]+=1
    if status=="covered":
        covered+=mult;seeds+=n;maxden=max(maxden,extra);maxseeds=max(maxseeds,n)
    else:
        unresolved.append((j,o,status,n,extra))
    if (j+1)%250==0:
        print("at orbit",j+1,"seconds",round(time.monotonic()-t,1),dict(stats),flush=True)
    if time.monotonic()-t>230:break
print("k>=4 interval",start,j+1,"statuses",dict(stats),"labeled parities certified",covered,
      "LP seeds",seeds,"max seeds per orbit",maxseeds,"max seed denominator",maxden,
      "unresolved",unresolved,"seconds",round(time.monotonic()-t,2),flush=True)
```
