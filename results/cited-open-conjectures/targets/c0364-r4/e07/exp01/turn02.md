```python
import sys, pathlib, time, itertools, pickle
work = pathlib.Path("/tmp/ktt8_lwsy4oc5")
sys.path.insert(0,str(work))
src = r'''
import ctypes as C, ctypes.util, re, itertools, math, time
from collections import Counter
import numpy as np
import sympy as sp
import h8

lib=C.CDLL(ctypes.util.find_library("z3"))
def sig(name,args,result):
    f=getattr(lib,name)
    f.argtypes=args
    f.restype=result
    return f
P=C.c_void_p
mkcfg=sig("Z3_mk_config",[],P)
delcfg=sig("Z3_del_config",[P],None)
mkctx=sig("Z3_mk_context",[P],P)
delctx=sig("Z3_del_context",[P],None)
ev=sig("Z3_eval_smtlib2_string",[P,C.c_char_p],C.c_char_p)
class Solver:
    def __init__(self):
        cfg=mkcfg()
        self.ctx=mkctx(cfg)
        delcfg(cfg)
        self.cmd("(set-option :print-success false)")
    def cmd(self,txt):
        out=ev(self.ctx,txt.encode()).decode().strip()
        if "(error " in out: raise ValueError(out[:1500])
        return out
    def close(self):
        if self.ctx:
            delctx(self.ctx)
            self.ctx=None
    def check(self,ms):
        return self.cmd("(set-option :timeout %d)(check-sat)"%ms)
    def vals(self,vs):
        out=self.cmd("(get-value ("+" ".join(vs)+"))")
        nums=re.findall(r"\(\w+\s+(-?\d+|\(-\s+\d+\))\)",out)
        assert len(nums)==len(vs),(vs,out)
        return np.array([int(t.replace("(","").replace(")","").replace(" ","")) for t in nums],dtype=np.int64)
def decl(vs,typ):
    return "".join("(declare-const %s %s)"%(v,typ) for v in vs)
def assert_(expr): return "(assert "+expr+")"
def many(op,vs,empty):
    vs=list(vs)
    return empty if not vs else vs[0] if len(vs)==1 else "("+op+" "+" ".join(vs)+")"
def And(v): return many("and",v,"true")
def Or(v): return many("or",v,"false")
def dot(row,vs):
    terms=[]
    for i in np.flatnonzero(row):
        t=int(row[i]); v=vs[i]
        terms.append(v if t==1 else "(- %s)"%v if t==-1 else "(* %d %s)"%(t,v))
    return many("+",terms,"0")
def names(p,n): return [p+str(i) for i in range(n)]
S=names("s",84)
U=names("u",21)
si=np.arange(84)
sbase=decl(S,"Int")+"".join(assert_("(>= %s 0)"%v) for v in S)
# Sparse exact characterization of realizable integral rhombus slacks.
eqs=[]
for i in h8.I:
    ix=np.flatnonzero(h8.R[:,i]==1)
    assert len(ix)==6
    for v in sp.Matrix(h8.R[ix].T).nullspace():
        v=v*sp.ilcm(*[t.q for t in v])
        row=np.zeros(84,dtype=int)
        row[ix]=np.array(v,dtype=int).ravel()
        eqs.append(row)
        sbase+=assert_("(= %s 0)"%dot(row,S))
free=[i for i in range(45) if i not in (0,1,2)]
R0=sp.Matrix(h8.R[:,free])
pivs=list(R0.T.rref()[1])
inv=R0[pivs,:].inv()
assert len(pivs)==42 and all(t.q==1 for t in inv) and h8.rank(np.array(eqs))==42
inv=np.array(inv,dtype=np.int64)
def hive(s):
    h=np.zeros(45,dtype=np.int64)
    h[free]=inv@s[pivs]
    assert np.array_equal(h8.R@h,s)
    return h
def boundary(h):
    E=lambda pts:tuple(map(int,np.diff([h[h8.vi[p]] for p in pts])))
    a=E([(0,j) for j in range(9)])
    b=E([(i,8) for i in range(9)])
    c=E([(j,j) for j in range(9)])
    x=max(0,-min(a)); y=max(0,-min(b),-min(c)-x)
    bd=tuple(tuple(v+k for v in p) for p,k in [(a,x),(b,y),(c,x+y)])
    assert all(min(p)>=0 and all(f>=g for f,g in zip(p,p[1:])) for p in bd)
    return bd

def reqexpr(a):
    return And("(>= %s %d)"%(S[i],a[i]) for i in np.flatnonzero(a))
def cut(a):
    return assert_(Or("(< %s %d)"%(S[i],a[i]) for i in np.flatnonzero(a)))
def cut_orbit(a):
    return "".join(cut(np.array(b)) for b in sorted(set(map(tuple,a[h8.perms]))))
coord=[h8.V[t] for t in h8.I]
def adj(i,j):
    a,b=coord[i]; c,d=coord[j]
    return (a-c,b-d) in {(0,1),(1,0),(1,1),(0,-1),(-1,0),(-1,-1)}
def cheap_moves():
    cols=[]
    for k in (1,2,3):
        for p in itertools.combinations(range(21),k):
            if k>1 and sum(adj(i,j) for i,j in itertools.combinations(p,2))<k-1: continue
            u=np.zeros(21,dtype=np.int64); u[list(p)]=1
            cols.extend([-u,u])
    return np.array(cols)
moves=cheap_moves()
deficits=np.maximum(0,-moves@h8.D.T)
def movefilter(kind):
    clauses=[]; ms=[]
    for i,a in enumerate(deficits):
        chk=reqexpr(a)
        if kind=="span" and i%2==0:
            # At the lex-least integral anchor no all-negative move is feasible.
            clauses.append(assert_("(not %s)"%chk))
        else:
            name="m"+str(i)
            clauses.append("(define-fun %s () Bool %s)"%(name,chk))
            ms.append(name)
    clauses.append(assert_("((_ at-most 2) "+" ".join(ms)+")"))
    return "".join(clauses)

def projections(kind,p):
    k=len(p)
    assert k==(2 if kind=="plane" else 3)
    txt=""
    if kind=="plane":
        for j in range(k):
            v=names("v%d_"%j,21)
            txt+=decl(v,"Real")
            for t,c in enumerate(p):
                txt+=assert_("(= %s %d)"%(v[c],int(j==t)))
            for i,r in enumerate(h8.D):
                txt+=assert_(Or(["(> %s 0)"%S[i],"(= %s 0)"%dot(r,v)]))
    else:
        o=names("o",k)
        txt+=decl(o,"Real")
        for j in range(k+1):
            v=names("v%d_"%j,21)
            txt+=decl(v,"Real")
            for t,c in enumerate(p):
                txt+=assert_("(= %s %s)"%(v[c],o[t] if j!=t else "(+ 1 %s)"%o[t]))
            for i,r in enumerate(h8.D):
                txt+=assert_(Or(["(> %s 0)"%S[i],"(>= %s 0)"%dot(r,v)]))
    return txt
def block_point(u):
    return assert_(Or("(distinct %s %s)"%(v,int(t)) for v,t in zip(U,u)))
def offsets(s,stop=3,skipzero=True,ms=12000):
    z=Solver()
    try:
        z.cmd(decl(U,"Int")+"".join(assert_("(>= %s %d)"%(dot(r,U),-int(t))) for r,t in zip(h8.D,s)))
        if skipzero: z.cmd(block_point(np.zeros(21,dtype=int)))
        ans=[]
        while len(ans)<stop:
            st=z.check(ms)
            if st=="unsat":return ans,True
            if st!="sat":raise RuntimeError("offset enumeration "+st)
            u=z.vals(U)
            assert min(s+h8.D@u)>=0 and not any(np.array_equal(u,v) for v in ans)
            ans.append(u); z.cmd(block_point(u))
        return ans,False
    finally:
        z.close()
def candidate(s,us,d,l):
    h=hive(s)
    print("EXHAUSTED boundary",boundary(h),"normalized full hive",h.tolist(),
          "base offsets",[u.tolist() for u in us],"span,lineality",d,l,flush=True)
    laws={0,1}
    for m in range(2,22):
        pred=[2*m+1,math.comb(m+2,2)]
        zs,ex=offsets(m*s,max(pred)+1,False)
        laws={i for i in laws if len(zs)==pred[i] and ex}
        print("stretch",m,"count" if ex else "at least",len(zs),"surviving",laws,flush=True)
        if not laws:break

def run(kind,p,allcuts,seconds=25,stepms=8000):
    z=Solver(); stats=Counter()
    try:
        z.cmd(sbase+projections(kind,p)+movefilter(kind))
        for a in allcuts.values(): z.cmd(cut_orbit(a))
        start=time.monotonic()
        while time.monotonic()-start<seconds:
            st=z.check(min(stepms,max(100,int(1000*(seconds-(time.monotonic()-start))))))
            if st!="sat":
                stats[st]+=1; break
            s=z.vals(S); h=hive(s)
            d,l,*_=h8.cone(s)
            assert (d>=3 if kind=="span" else l>=2)
            us,ex=offsets(s)
            if ex:
                candidate(s,us,d,l)
                stats["exhausted"]+=1; break
            a=np.maximum(0,np.max([-h8.D@u for u in us],axis=0))
            assert np.all(a<=s)
            key=min(r.tobytes() for r in a[h8.perms])
            assert key not in allcuts
            allcuts[key]=a
            z.cmd(cut_orbit(a))
            stats["cuts"]+=1
        print(kind,p,[coord[i] for i in p],dict(stats),"seconds",round(time.monotonic()-start,2),flush=True)
        return stats
    finally: z.close()
'''
(work/"search8.py").write_text(src)
import search8 as e
print("unrestricted realizability equations",len(e.eqs),"unimodular reconstruction",
      e.inv.shape,"prefilter moves",len(e.moves),flush=True)
cuts={}
for kind,p in [("plane",(0,1)),("plane",(0,3)),("span",(0,1,2)),("span",(0,3,7))]:
    e.run(kind,p,cuts,seconds=50,stepms=30000)
with (work/"globalcuts.pkl").open("wb") as f: pickle.dump(cuts,f)
print("distinct global offset cuts modulo triangle symmetry",len(cuts))
```
