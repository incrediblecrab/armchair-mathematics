```python
import ctypes as C
from ctypes.util import find_library
from itertools import combinations, product
from fractions import Fraction
from collections import Counter
from time import monotonic
import re
import numpy as np

start = monotonic()
deadline = start + 265
nodes = [(i,j) for j in range(8) for i in range(j+1)]
idx = {v:k for k,v in enumerate(nodes)}
inside = [(i,j) for i,j in nodes if 0<i<j<7]
I = [idx[v] for v in inside]
R = []
for j in range(7):
    for i in range(j):
        R.append(tuple(idx[v] for v in ((i,j),(i+1,j+1),(i+1,j),(i,j+1))))
    for i in range(1,j+1):
        R.append(tuple(idx[v] for v in ((i,j),(i-1,j),(i-1,j-1),(i,j+1))))
        R.append(tuple(idx[v] for v in ((i,j),(i,j+1),(i-1,j),(i+1,j+1))))
F = np.zeros((63,36), dtype=np.int16)
for r,(a,b,c,d) in enumerate(R):
    F[r,[a,b]]=1
    F[r,[c,d]]=-1
D = F[:,I]
edgeid = {frozenset((a,b)):r for r,(a,b,c,d) in enumerate(R)}
eqs = []
for i,j in inside:
    rs = [edgeid[frozenset((idx[i,j],idx[i+x,j+y]))]
          for x,y in ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))]
    for a,b,c,d in ((rs[0],rs[1],rs[3],rs[4]),(rs[1],rs[2],rs[4],rs[5])):
        assert np.array_equal(F[a]+F[b],F[c]+F[d])
        eqs.append((a,b,c,d))

keys = [
(0,-1,1,-1),(0,-1,1,1),(0,1,1,-1),(0,1,4,1),
(1,-1,2,-1),(1,-1,2,1),(1,-1,3,-1),(1,-1,3,1),
(1,-1,4,-1),(1,-1,4,1),(1,1,3,-1),(1,1,4,-1),
(1,1,5,1),(1,1,7,1),(3,-1,4,-1),(3,-1,4,1),
(3,1,4,-1),(3,1,8,1),(4,-1,7,-1),(4,-1,7,1)]
Z = C.CDLL(find_library("z3"))
def bind(name,ret,*args):
    f=getattr(Z,name); f.restype=ret; f.argtypes=list(args); return f
mkcfg=bind("Z3_mk_config",C.c_void_p)
mkctx=bind("Z3_mk_context",C.c_void_p,C.c_void_p)
dcfg=bind("Z3_del_config",None,C.c_void_p)
dctx=bind("Z3_del_context",None,C.c_void_p)
ev=bind("Z3_eval_smtlib2_string",C.c_char_p,C.c_void_p,C.c_char_p)
class Solver:
    def __init__(self,text):
        c=mkcfg(); self.z=mkctx(c); dcfg(c)
        self.add(text)
    def run(self,text):
        return ev(self.z,text.encode()).decode().strip()
    def add(self,text):
        if text:
            ans=self.run(text)
            assert not ans,ans
    def check(self,ms):
        ans=self.run("(set-option :timeout %d)\n(check-sat)"%max(1,int(ms)))
        assert ans in ("sat","unsat","unknown"),ans
        return ans
    def close(self): dctx(self.z)

def number(expr):
    if isinstance(expr,str): return Fraction(expr)
    if expr[0]=="-": return -number(expr[1])
    assert expr[0]=="/",expr
    return number(expr[1])/number(expr[2])
def values(sol,names):
    tokens=re.findall(r"\(|\)|[^\s()]+",sol.run("(get-value ("+" ".join(names)+"))"))
    stack=[[]]
    for t in tokens:
        if t=="(": stack.append([])
        elif t==")":
            v=stack.pop()
            stack[-1].append(v)
        else: stack[-1].append(t)
    v={k:number(x) for k,x in stack[0][0]}
    return [v[k] for k in names]
def asrt(x): return "(assert "+x+")"
def ors(xs): return "(or "+" ".join(xs)+")"
def literal(v):
    v=int(v)
    return str(v) if v>=0 else "(- %d)"%(-v)
def form(row,names):
    terms=[names[k] if row[k]==1 else "(- %s)"%names[k] for k in np.flatnonzero(row)]
    return "(+ "+" ".join(terms)+")" if len(terms)>1 else (terms or ["0"])[0]
def declare(names,typ):
    return ["(declare-const %s %s)"%(v,typ) for v in names]
s=["s%d"%k for k in range(63)]
y=["y%d"%k for k in range(15)]
w=["w%d"%k for k in range(15)]
dr=["d%d"%k for k in range(63)]
dwdef=["(define-fun %s () Int %s)"%(dr[r],form(D[r],w)) for r in range(63)]
def exclude(names,vec):
    return asrt(ors(["(distinct %s %s)"%(v,literal(x)) for v,x in zip(names,vec)]))
def lower(names,v):
    return [asrt("(>= %s %s)"%(x,literal(t))) for x,t in zip(names,v)]
def enc(cl):
    return asrt(ors(["(<= s%d %d)"%(r,t) for r,t in cl]))

# Signed sparse moves and signed indicator moves from each base vertex.
Id=np.eye(15,dtype=np.int16)
W0=[]
for size in range(1,5):
    for ps in combinations(range(15),size):
        for signs in product((-1,1),repeat=size):
            v=np.zeros(15,dtype=np.int8); v[list(ps)]=signs; W0.append(v)
B=((np.arange(1,1<<15)[:,None]>>np.arange(15))&1).astype(np.int8)
W=np.unique(np.vstack((W0,B,-B)),axis=0)
del W0,B
DW=W@D.T
def initial_cuts(O,L):
    acc=set()
    for o in O:
        T=-(DW+(D@o))
        need=T>L
        costs=np.sum(need,axis=1)
        for obj in O:
            costs[np.all(W==obj-o,axis=1)]=64
        if np.any(costs==0): return {()}
        for k in np.flatnonzero(costs<=3):
            acc.add(tuple((int(r),int(T[k,r])-1) for r in np.flatnonzero(need[k])))
    return acc

def recover(sl):
    # Set the affine gauge, then extend across elementary rhombi.
    f=[None]*36
    for v in ((0,0),(0,1),(1,1)): f[idx[v]]=0
    while None in f:
        progress=False
        for r,verts in enumerate(R):
            miss=[k for k in verts if f[k] is None]
            if len(miss)!=1: continue
            k=miss[0]
            f[k]=int(F[r,k])*(int(sl[r])-sum(int(F[r,v])*f[v] for v in verts if v!=k))
            progress=True
        assert progress
    assert np.array_equal(F@np.array(f),sl)
    paths=[[idx[0,j] for j in range(8)],[idx[i,7] for i in range(8)],
           [idx[j,j] for j in range(8)]]
    def parts():
        return tuple(tuple(f[v]-f[u] for u,v in zip(path,path[1:])) for path in paths)
    l,m,v=parts()
    a=max(0,-min(l),-min(v)); b=max(0,-min(m))
    f=[t+a*j+b*i for t,(i,j) in zip(f,nodes)]
    triple=parts()
    assert all(t[-1]>=0 and all(i>=j for i,j in zip(t,t[1:])) for t in triple)
    return triple,np.array([f[k] for k in I],dtype=np.int64)

def stretched(sl,anchor,O,yy):
    triple,base0=recover(sl)
    assert np.array_equal(base0,anchor)
    base=sorted(tuple(map(int,anchor+o)) for o in O)
    print("CANDIDATE partitions",triple,"ordered base",base,"Y15",
          tuple(map(int,15*anchor+yy)),flush=True)
    for m in range(1,16):
        S=Solver("\n".join(["(set-logic QF_LIA)"]+declare(w,"Int")+dwdef+lower(dr,-m*sl)))
        sums={tuple(map(int,i*O[1]+j*O[2])) for i in range(m+1) for j in range(m+1-i)}
        hives=set()
        try:
            while True:
                ans=S.check(12000)
                assert ans!="unknown","incomplete stretched enumeration"
                if ans=="unsat": break
                x=tuple(map(int,values(S,w)))
                assert min(D@np.array(x)+m*sl)>=0 and x not in hives
                hives.add(x); S.add(exclude(w,x))
        finally: S.close()
        assert sums<=hives
        if m==1: assert hives==sums and len(hives)==3
        if hives-sums:
            print("CERTIFICATE first scale",m,"exact H",len(hives),"base sums",len(sums),
                  "extra hive",tuple(map(int,m*anchor+np.array(min(hives-sums)))),flush=True)
            return
    raise AssertionError("scale-15 witness not reproduced")

def test(key,end):
    p,a,q,b=key
    O=[0*Id[p],a*Id[p],b*Id[q]]
    L=np.max([-D@o for o in O],axis=0)
    cuts=initial_cuts(O,L)
    if () in cuts: return "forced fourth",{}
    def outer(typ):
        xs=["(set-logic QF_L%s)"%("RA" if typ=="Real" else "IA")]
        xs+=declare(s+y,typ)+lower(s,L)
        xs += [asrt("(= (+ s%d s%d) (+ s%d s%d))"%t) for t in eqs]
        xs += [asrt("(>= (+ (* 15 s%d) %s) 0)"%(r,form(row,y))) for r,row in enumerate(D)]
        px=y[p] if a==1 else "(- %s)"%y[p]
        qx=y[q] if b==1 else "(- %s)"%y[q]
        outside=["(>= %s 1)"%y[k] for k in range(15) if k not in (p,q)]
        outside+=["(<= %s (- 1))"%y[k] for k in range(15) if k not in (p,q)]
        outside+=["(<= %s (- 1))"%px,"(<= %s (- 1))"%qx,"(>= (+ %s %s) 16)"%(px,qx)]
        xs += [asrt(ors(outside))]+[enc(c) for c in sorted(cuts)]
        return Solver("\n".join(xs))
    sub=Solver("\n".join(["(set-logic QF_LIA)"]+declare(w,"Int")+dwdef+[exclude(w,o) for o in O]))
    def fourth(upper):
        sub.add("(push)\n"+"\n".join(lower(dr,-upper)))
        try:
            ans=sub.check(min(900,1000*(end-monotonic())))
            if ans!="sat": return ans,None
            v=np.array(list(map(int,values(sub,w))),dtype=np.int64)
            assert min(D@v+upper)>=0 and not any(np.array_equal(v,o) for o in O)
            return ans,v
        finally: sub.add("(pop)")
    typ="Real"; Q=outer(typ); counts=Counter()
    try:
        while monotonic()<end:
            ans=Q.check(1000*(end-monotonic()))
            if ans!="sat": return ans,counts
            raw=values(Q,s)
            # If ceil(s) admits a fourth displacement, its no-fourth cut
            # is violated by this real model, even when s itself is fractional.
            upper=np.array([-((-v.numerator)//v.denominator) for v in raw],dtype=np.int64)
            ans,v=fourth(upper)
            if ans=="unknown": return "fourth oracle timeout",counts
            if ans=="unsat":
                if typ=="Real":
                    counts["LIA restarts"]+=1
                    Q.close(); typ="Int"; Q=outer(typ); continue
                dy=np.array(list(map(int,values(Q,y))),dtype=np.int64)
                assert min(15*upper+D@dy)>=0
                assert not any(np.array_equal(dy,i*O[1]+j*O[2])
                               for i in range(16) for j in range(16-i))
                triple,anchor=recover(upper)
                print("validated boundary",triple,flush=True)
                stretched(upper,anchor,O,dy)
                return "counterexample",counts
            counts["fourth models"]+=1
            # Minimize the slack increments of a fourth hive, retaining
            # only changes certified feasible by the integer oracle.
            req=np.maximum(L,-D@v)
            for r in sorted(np.flatnonzero(req>L),key=lambda r:-int(req[r]-L[r])):
                if req[r]==L[r] or monotonic()>=end: continue
                trial=req.copy(); trial[r]=L[r]
                chk,v2=fourth(trial)
                if chk=="sat":
                    req=np.maximum(L,-D@v2)
                    assert np.all(req<=trial)
            cl=tuple((int(r),int(req[r])-1) for r in np.flatnonzero(req>L))
            if not cl: return "forced fourth",counts
            assert cl not in cuts and all(raw[r]>t for r,t in cl)
            cuts.add(cl); Q.add(enc(cl))
        return "unknown",counts
    finally:
        Q.close(); sub.close()

status={}; diagnostics=Counter()
for i,key in enumerate(keys):
    end=min(deadline,monotonic()+max(0,(deadline-monotonic())/(len(keys)-i)))
    ans,st=test(key,end)
    diagnostics.update(st); status[key]=ans
    print(key,ans,dict(st),"elapsed",round(monotonic()-start,1),flush=True)
    if ans=="counterexample": break
print("remaining 20 unit-square orbit results",dict(Counter(status.values())),
      "diagnostics",dict(diagnostics),flush=True)
```
