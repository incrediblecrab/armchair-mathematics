```python
import ctypes as ct, ctypes.util, itertools, math, re, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Cover entire parity classes, with k unbounded, by exact certificates.
# A seed palette of mass h and vertex marginals (h-1)/2 costs H_e on
# edge e. To reach q=2k+1, add complementary columns of total mass q-h.
# This works if L>=H and L(C)-H(C)>=q-h on every signed odd cycle C:
# the planar signed odd-cycle cover polyhedron is the dominant of the
# conflict vectors (apply the paper's integrality result on the subdivision
# with lengths 1/2, copying the edge coordinate as total path length).
# Thus one palette can certify an infinite polyhedral region of states.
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
M=np.arange(128,dtype=int)
V=np.array([(M>>v)&1 for v in range(7)])
D=np.array([V[u]^V[v] for u,v in E])
eq=np.array([2*row-1 for row in V])
z=ct.CDLL(ctypes.util.find_library("z3")); P=ct.c_void_p
def bind(n,r,*a):
    f=getattr(z,n);f.argtypes=list(a);f.restype=r;return f
cfgnew=bind("Z3_mk_config",P); ctxnew=bind("Z3_mk_context",P,P)
ctxdel=bind("Z3_del_context",None,P);cfgdel=bind("Z3_del_config",None,P)
ev=bind("Z3_eval_smtlib2_string",ct.c_char_p,P,ct.c_char_p)
def sumexpr(terms):return "(+ "+" ".join(terms)+")"
def ceildiv(a,b):return -((-a)//b)
def cover(o,limit=60,budget=13):
    odd=np.array([(o>>i)&1 for i in range(15)],dtype=int);base=2-odd
    cs=sorted(c for c in Cs if (o&c).bit_count()%2)
    C=np.array([[(c>>i)&1 for i in range(15)] for c in cs],dtype=int).reshape(-1,15)
    B=np.where(odd[:,None],1-D,D)
    # Rows for h <= q, H_e <= L_e, H(C)-h <= 2+slack(C).
    F=np.vstack((np.ones(128,dtype=int),B,C@B-1))
    # Write admissibility/profile using integer coordinates:
    # q=2k+1; L=base+2a; L(C)-q=(base(C)-1)+2(a(C)-k).
    O=np.r_[1,base,C@base-1]
    names=["k"]+[f"a{i}" for i in range(15)]+[f"t{i}" for i in range(len(cs))]
    lower=np.r_[4,np.zeros(15,dtype=int),(3-C@base)//2+1]
    # The last lower bound must encode L(C)-q>=2, i.e. (3-base(C))/2.
    lower[16:]=(3-C@base)//2
    init=["(set-logic QF_LIA)","(set-option :timeout 1600)"]
    for s,lo in zip(names[:16],lower):
        init.extend([f"(declare-const {s} Int)",f"(assert (>= {s} {lo}))"])
    for j,c in enumerate(cs):
        su=sumexpr([f"a{i}" for i in range(15) if c>>i&1])
        init+= [f"(define-fun t{j} () Int (- {su} k))",f"(assert (>= t{j} {lower[16+j]}))"]
    cfg=cfgnew();ctx=ctxnew(cfg)
    def cmd(s):return ev(ctx,s.encode()).decode().strip()
    cmd("\n".join(init))
    def exclude(prof):
        bad=[f"(< {s} {int(v)})" for s,v,lo in zip(names,prof,lower) if v>lo]
        cmd("(assert "+("(or "+" ".join(bad)+")" if bad else "false")+")")
    def profile(X,den):
        Y=F.astype(object)@X
        return [ceildiv(int(y)-int(off)*den,2*den) for y,off in zip(Y,O)]
    # mass 1 on empty branch set is already a useful infinite-region seed.
    X=np.zeros(128,dtype=object);X[0]=1;exclude(profile(X,1))
    start=time.monotonic(); maxden=1
    try:
        for j in range(limit):
            status=cmd("(check-sat)")
            if status!="sat":return status,j,maxden
            model=cmd("(get-value ("+" ".join(names[:16])+"))")
            vals={s:int(x) for s,x in re.findall(r"\((k|a\d+) (\d+)\)",model)}
            k=vals["k"];a=np.array([vals[f"a{i}"] for i in range(15)])
            q=2*k+1;L=base+2*a
            caps=np.r_[q,L,C@L-q]
            # Minimize hinge costs above the universal lower bounds in the
            # profile. Excess in cycles matters more than palette size alone.
            floor=O+2*lower
            m=len(F)
            A=np.block([[F,np.zeros((m,m))],[F,-np.eye(m)]])
            obj=np.r_[np.ones(128)*0.0001,1.,np.ones(15)*3,np.ones(len(cs))]
            res=linprog(obj,A_ub=A,b_ub=np.r_[caps,floor],
                        A_eq=np.c_[eq,np.zeros((7,m))],b_eq=-np.ones(7),
                        method="highs-ds")
            if not res.success:return "unresolved endpoint LP",j,(k,L.tolist(),res.status)
            xs=[Fraction(float(x)).limit_denominator(100000) for x in res.x[:128]]
            den=math.lcm(*(x.denominator for x in xs))
            X=np.array([int(x*den) for x in xs],dtype=object)
            assert min(X)>=0 and all(eq@X==-den) and all(F.astype(object)@X<=caps.astype(object)*den)
            exclude(profile(X,den)); maxden=max(maxden,den)
            if time.monotonic()-start>budget:return "time",j+1,maxden
        return "limit",limit,maxden
    finally:
        ctxdel(ctx);cfgdel(cfg)
for o in [0,1,7,31,1023,32736,32735,32326,15471,32764,32767]:
    t=time.monotonic()
    print(o,cover(o),round(time.monotonic()-t,2),"seconds",flush=True)
```
