```python
import ctypes as C, ctypes.util, itertools, math, re, time
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# All collinear triples 0,+U,-U with U NOT a signed indicator, with
# no bound on U or the boundary. A signed indicator feasible at ANY
# of the three anchors gives a fourth hive, not merely a different anchor.
T=time.monotonic()
V=[(i,j) for j in range(9) for i in range(j+1)]
vi={v:k for k,v in enumerate(V)}
I=[k for k,(i,j) in enumerate(V) if 0<i<j<8]
co=[V[k] for k in I]
rows=[]
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        pts=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in pts):
            r=np.zeros(45,dtype=np.int64)
            for v,t in zip(pts,(-1,1,1,-1)):r[vi[v]]=t
            rows.append(r)
R=np.array(rows); D=R[:,I]
lib=C.CDLL(ctypes.util.find_library("z3")); P=C.c_void_p
def sig(n,args,res):
    f=getattr(lib,n); f.argtypes=args; f.restype=res
    return f
cfg=sig("Z3_mk_config",[],P); dcfg=sig("Z3_del_config",[P],None)
ctx=sig("Z3_mk_context",[P],P); dctx=sig("Z3_del_context",[P],None)
ev=sig("Z3_eval_smtlib2_string",[P,C.c_char_p],C.c_char_p)
class Z:
    def __init__(self):
        c=cfg(); self.c=ctx(c); dcfg(c)
        self.cmd("(set-option :print-success false)")
    def cmd(self,t):
        out=ev(self.c,t.encode()).decode().strip()
        assert "(error " not in out,out[:500]
        return out
    def check(self,ms):
        return self.cmd("(set-option :timeout %d)(check-sat)"%max(1,int(ms)))
    def vals(self,vs):
        out=self.cmd("(get-value ("+" ".join(vs)+"))")
        nums=re.findall(r"\(\w+\s+(-?\d+|\(-\s+\d+\))\)",out)
        assert len(nums)==len(vs),out
        return np.array([int(t.replace("(","").replace(")","").replace(" ","")) for t in nums],dtype=np.int64)
    def close(self): dctx(self.c)
def ls(p,n):return [p+str(i) for i in range(n)]
def dec(v,t):return "".join("(declare-const %s %s)"%(x,t) for x in v)
def ass(x):return "(assert "+x+")"
def many(op,xs,empty):
    xs=list(xs)
    return empty if not xs else xs[0] if len(xs)==1 else "("+op+" "+" ".join(xs)+")"
def Or(xs):return many("or",xs,"false")
def And(xs):return many("and",xs,"true")
def dot(a,vs):
    return many("+",(vs[i] if a[i]==1 else "(- %s)"%vs[i] if a[i]==-1
                     else "(* %d %s)"%(a[i],vs[i]) for i in np.flatnonzero(a)),"0")
def bits(k):
    while k:
        v=k&-k;yield v.bit_length()-1;k-=v

S=ls("s",84); U=ls("u",21); G=ls("g",84)
base=dec(S,"Int")+dec(U,"Int")
for i in range(84):
    base+="(define-fun %s () Int %s)"%(G[i],dot(D[i],U))
    base+=ass("(>= %s %s)"%(S[i],G[i]))+ass("(>= %s (- %s))"%(S[i],G[i]))
eqs=[]
for i in I:
    ix=np.flatnonzero(R[:,i]==1)
    for v in sp.Matrix(R[ix].T).nullspace():
        v=v*sp.ilcm(*(t.q for t in v))
        r=np.zeros(84,dtype=np.int64); r[ix]=np.array(v,dtype=np.int64).ravel()
        eqs.append(r);base+=ass("(= %s 0)"%dot(r,S))
M=sp.Matrix(R[:,3:]); piv=list(M.T.rref()[1]); inv=M[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv) and sp.Matrix(np.array(eqs)).rank()==42
assert not np.any(np.array(eqs)@R)
inv=np.array(inv,dtype=np.int64)
def boundary(s):
    h=np.r_[np.zeros(3,dtype=np.int64),inv@s[piv]]
    assert np.array_equal(R@h,s)
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    a=edge([(0,j) for j in range(9)]);b=edge([(i,8) for i in range(9)]);c=edge([(j,j) for j in range(9)])
    x=max(0,-min(a));y=max(0,-min(b),-min(c)-x)
    parts=tuple(tuple(v+k for v in t) for t,k in [(a,x),(b,y),(c,x+y)])
    assert all(min(t)>=0 and all(f>=g for f,g in zip(t,t[1:])) for t in parts)
    return parts,h

# Each key encodes deficit >=1 in its first 84 bits and >=2 in the
# next 84. Use all 2(2^21-1) signed indicators for the cheap static cuts.
half=((np.arange(1024)[:,None]>>np.arange(10))&1).astype(np.int8)
big=((np.arange(2048)[:,None]>>np.arange(11))&1).astype(np.int8)
L=half@D[:,:10].T.astype(np.int8); H=big@D[:,10:].T.astype(np.int8)
cheap={}
for j in range(2048):
    f=L+H[j]
    for sg in (-1,1):
        a=np.maximum(0,-f if sg==1 else f)
        ix=np.flatnonzero(a.sum(axis=1,dtype=np.int16)<=9)
        if not len(ix):continue
        p1=np.packbits(a[ix]>0,axis=1,bitorder="little")
        p2=np.packbits(a[ix]>1,axis=1,bitorder="little")
        for i,k1,k2 in zip(ix,p1,p2):
            code=sg*((j<<10)+int(i))
            if code:
                k=int.from_bytes(k1.tobytes(),"little")|(int.from_bytes(k2.tobytes(),"little")<<84)
                cheap.setdefault(k,code)
chosen={}
for k in sorted(cheap,key=lambda a:(a.bit_count(),a)):
    assert k
    t=(k-1)&k
    while t and t not in chosen:t=(t-1)&k
    if not t:chosen[k]=cheap[k]
def maskvec(code):
    return np.array([(abs(code)>>j)&1 for j in range(21)],dtype=np.int64)*int(np.sign(code))
def key(a):
    return sum(1<<int(i) for i in np.flatnonzero(a>0)) | sum(1<<(84+int(i)) for i in np.flatnonzero(a>1))
for k,code in chosen.items():assert key(-D@maskvec(code))==k
E={}; EB={}
for j in (0,-1,1):
    E[j]=S if not j else ["(%s %s %s)"%("+" if j==1 else "-",s,g) for s,g in zip(S,G)]
    EB[j]=[]
    for k in (1,2):
        vs=ls("b%d_%d_"%(j+1,k),84)
        base+=dec(vs,"Bool")+"".join(ass("(= %s (>= %s %d))"%(v,x,k)) for v,x in zip(vs,E[j]))
        EB[j]+=vs
def exclude(j,k):return ass(Or("(not %s)"%EB[j][i] for i in bits(k)))
base+="".join(exclude(0,k) for k in chosen)
# Also force incompatibility of feasible signed indicators at the endpoints.
base+="".join(exclude(j,k) for k in chosen if k.bit_count()<=6 for j in (-1,1))

# Adaptive level-set moves. Since U has a positive maximum and either a
# negative entry or a strictly intermediate positive entry, its top-level
# and positive-level masks can never equal U or a nonzero multiple of U.
def adaptive(p):
    txt=""
    for nm,cmp in [("top",lambda u:"(= %s %s)"%(u,U[p])),
                   ("pos",lambda u:"(> %s 0)"%u)]:
        w=ls(nm,21)
        for t,u in zip(w,U):txt+="(define-fun %s () Int (ite %s 1 0))"%(t,cmp(u))
        dw=ls(nm+"d",84)
        for t,r in zip(dw,D):txt+="(define-fun %s () Int %s)"%(t,dot(r,w))
        for j in (0,-1,1):
            for sg in ("+","-"):
                txt+=ass(Or("(< (%s %s %s) 0)"%(sg,t,a) for t,a in zip(E[j],dw)))
    return txt
def block(vs,u):
    return ass(Or("(distinct %s %d)"%(v,t) for v,t in zip(vs,u)))
def osolve(s,skip=(),deadline=None):
    z=Z(); w=ls("w",21)
    z.cmd(dec(w,"Int")+"".join(ass("(>= %s %d)"%(dot(r,w),-v)) for r,v in zip(D,s)))
    for u in skip:z.cmd(block(w,u))
    return z,w
def intvec(v):
    f=[Fraction(float(x)).limit_denominator(10**6) for x in v]
    t=math.lcm(*(x.denominator for x in f))
    z=[x.numerator*(t//x.denominator) for x in f];g=math.gcd(*z) or 1
    return np.array([x//g for x in z],dtype=object)
def cone(s):
    A=D[s==0];m=len(A)
    if not m:return 21,21
    z=linprog(np.r_[np.zeros(21),-np.ones(m)],A_ub=np.c_[-A,np.eye(m)],
              b_ub=np.zeros(m),bounds=[(None,None)]*21+[(0,1)]*m,method="highs")
    assert z.success
    y=intvec(z.x[:21]);q=intvec(-z.ineqlin.marginals);ay=A.astype(object)@y
    assert min(ay)>=0 and min(q)>=0 and not np.any(A.T.astype(object)@q) and np.all((ay>0)==(q==0))
    return 21-sp.Matrix(A[q>0]).rank(),21-sp.Matrix(A).rank()
def stretches(s):
    laws={0,1}
    for m in range(2,22):
        pred=[2*m+1,math.comb(m+2,2)]
        z,w=osolve(m*s);count=0
        try:
            while True:
                st=z.check(7000)
                if st!="sat":break
                u=z.vals(w);assert min(m*s+D@u)>=0
                count+=1;z.cmd(block(w,u))
            print("scale",m,"exact" if st=="unsat" else "lower bound",count,flush=True)
            if st!="unsat":return
            laws={i for i in laws if count==pred[i]}
            if not laws:return
        finally:z.close()
print("signed indicators scanned",2*(2**21-1),"cheap deficit keys",len(cheap),
      "minimal cheap blockers",len(chosen),"endpoint blockers per sign",
      sum(k.bit_count()<=6 for k in chosen),"setup seconds",round(time.monotonic()-T,2),flush=True)

# Look for a violating signed indicator not covered by the static blockers.
# Rather than construct a multi-million-row array per model, one exact
# Boolean/integer feasibility call covers all masks, including disconnected ones.
def indicator(s,g):
    z=Z();w=ls("w",21);b=ls("b",21)
    try:
        z.cmd(dec(b,"Bool")+Or([])[:0]+"".join("(define-fun %s () Int (ite %s 1 0))"%(a,t)
                                                for a,t in zip(w,b))+ass(Or(b)))
        z.cmd(Or([])[:0]+ass(Or(And("(>= (%s %d %s) 0)"%("+" if sg==1 else "-",t,dot(r,w))
                                     for t,r in zip(s+j*g,D))
                                  for j in (0,1,-1) for sg in (1,-1))))
        st=z.check(2000)
        if st!="sat":return None
        a=z.vals(w)
        for j in (0,1,-1):
            for sg in (1,-1):
                u=sg*a
                if min(s+j*g+D@u)>=0:return j,u
        raise AssertionError
    finally:z.close()

def run(p,budget):
    t0=time.monotonic();z=Z();stats=Counter()
    try:
        txt=base+ass("(>= %s 1)"%U[p])
        for a in U:txt+=ass("(<= (- %s) %s %s)"%(U[p],a,U[p]))
        txt+=ass(Or(x for a in U for x in ["(< %s 0)"%a,And(["(> %s 0)"%a,"(< %s %s)"%(a,U[p])])]))
        # Every triggering midpoint has an off-axis cone direction. Kill
        # its pivot by subtracting a multiple of U (which is reversible).
        y=ls("y",21);txt+=dec(y,"Real")+ass("(= %s 0)"%y[p])
        txt+=ass(Or(x for a in y for x in ["(>= %s 1)"%a,"(<= %s (- 1))"%a]))
        for i,r in enumerate(D):txt+=ass(Or([EB[0][i],"(>= %s 0)"%dot(r,y)]))
        z.cmd(txt+adaptive(p))
        while time.monotonic()-t0<budget:
            st=z.check(1000*(budget-(time.monotonic()-t0)))
            if st!="sat":stats[st]+=1;break
            vals=z.vals(S+U);s,u=vals[:84],vals[84:];g=D@u
            parts,h=boundary(s)
            assert np.all(s>=np.abs(g)) and u[p]==max(abs(u)) and (min(u)<0 or any(0<a<u[p] for a in u))
            stats["realizable models"]+=1
            hit=indicator(s,g)
            if hit is not None:
                j,w=hit; a=-D@w;k=key(a)
                assert np.any(w) and min(s+j*g-a)>=0
                z.cmd("".join(exclude(e,k) for e in (0,-1,1)))
                stats["new signed-mask cuts"]+=1;continue
            ou,ws=osolve(s,[np.zeros(21,int),u,-u])
            try:
                st=ou.check(4000)
                if st=="unknown":stats["offset unknown"]+=1;break
                if st=="sat":
                    w=ou.vals(ws);a=-D@w
                    assert min(s-a)>=0 and np.any(w) and not any(np.array_equal(w,x) for x in (u,-u))
                    # An unrestricted fourth-point cut, valid unless this
                    # fixed move becomes one of the designated neighbors.
                    z.cmd(ass(Or(["(< %s %d)"%(S[i],a[i]) for i in np.flatnonzero(a>0)]+
                                 [And("(= %s %d)"%(x,t) for x,t in zip(U,v)) for v in (w,-w)])))
                    stats["general cuts"]+=1;continue
            finally:ou.close()
            d,l=cone(s)
            if d<3 and l<2:
                z.cmd(ass(Or(EB[0][i] for i in np.flatnonzero(s==0))))
                stats["nontrigger support cuts"]+=1;continue
            print("EXHAUSTIVE BASE boundary",parts,"normalized hive",h.tolist(),
                  "base offsets 0,+U,-U; U =",u.tolist(),"dimension,lineality",d,l,flush=True)
            stretches(s);stats["triggered base three"]+=1;break
    finally:z.close()
    print("nonindicator maximum pivot",co[p],dict(stats),"seconds",round(time.monotonic()-t0,2),flush=True)
    return stats
reps={}
for p,(i,j) in enumerate(co):reps.setdefault(tuple(sorted((i,j-i,8-j))),p)
proved=[]
for k,p in reps.items():
    st=run(p,min(51,279-(time.monotonic()-T)))
    if st["unsat"]:proved.append(k)
    if st["triggered base three"]:break
print("excluded nonindicator maximum-pivot classes",proved,"elapsed",round(time.monotonic()-T,2))
```
