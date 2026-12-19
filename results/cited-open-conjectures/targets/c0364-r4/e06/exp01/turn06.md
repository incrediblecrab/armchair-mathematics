```python
# Reduce the scale-15 search to finitely many triangle shapes without
# assuming in advance that the three base hives have small differences.
# If W gives every non-isolated integral hive a neighbor, then on a
# three-hive fiber the undirected W-graph has a vertex with two neighbors.
import ctypes as C
from ctypes.util import find_library
from itertools import permutations
from collections import Counter
from time import monotonic
import base64, hashlib, re, zlib
import numpy as np

start = monotonic()
deadline = start + 255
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
F = np.zeros((63,36),dtype=np.int16)
for r,(a,b,c,d) in enumerate(R):
    F[r,[a,b]]=1
    F[r,[c,d]]=-1
D=F[:,I]
syms=[]
for perm in permutations(range(3)):
    t=[]
    for i,j in inside:
        bary=(i,j-i,7-j)
        x,y,z=(bary[k] for k in perm)
        t.append(inside.index((x,x+y)))
    syms.append(t)
pivotreps=sorted({min(t[p] for t in syms) for p in range(15)})

# At A, any other hive A+v implies slacks >= L(v)=max(0,-Dv).
# A move w is then guaranteed if req(w)=max(0,-Dw) <= L(v).
B=((np.arange(1,1<<15)[:,None]>>np.arange(15))&1).astype(np.int16)
W=np.vstack((B,-B))
DW=W@D.T
def pack(rows):
    return np.packbits(np.pad(rows,((0,0),(0,1))),axis=1,bitorder="little").copy().view("<u8").ravel()
M1,M2=pack(DW<=-1),pack(DW<=-2)
assert int(DW.min())==-2
order=np.argsort(np.maximum(0,-DW).sum(axis=1),kind="stable")
covered=np.zeros(len(W),dtype=bool)
mins=[]
for i in order:
    if covered[i]: continue
    mins.append(int(i))
    covered |= ((M1 & M1[i])==M1[i]) & ((M2 & M2[i])==M2[i])
assert covered.all()
def req(v):
    return tuple((int(r),int(-x)) for r,x in enumerate(v) if x<0)
minreq=[req(DW[i]) for i in mins]
siglookup=set((int(M1[i]),int(M2[i])) for i in mins)
minimal_direction_ids=[i for i in range(len(W)) if (int(M1[i]),int(M2[i])) in siglookup]
print("indicator moves",len(W),"minimal requirement signatures",len(mins),
      "moves realizing a minimal signature",len(minimal_direction_ids),
      "signature sizes",dict(sorted(Counter(map(len,minreq)).items())),
      "pivot orbits",[(p,inside[p]) for p in pivotreps],flush=True)

Z=C.CDLL(find_library("z3"))
def bind(n,r,*a):
    f=getattr(Z,n);f.argtypes=list(a);f.restype=r;return f
mkcfg=bind("Z3_mk_config",C.c_void_p)
mkctx=bind("Z3_mk_context",C.c_void_p,C.c_void_p)
dcfg=bind("Z3_del_config",None,C.c_void_p)
dctx=bind("Z3_del_context",None,C.c_void_p)
ev=bind("Z3_eval_smtlib2_string",C.c_char_p,C.c_void_p,C.c_char_p)
class Solver:
    def __init__(self,src):
        c=mkcfg();self.z=mkctx(c);dcfg(c);self.add(src)
    def run(self,t):return ev(self.z,t.encode()).decode().strip()
    def add(self,t):
        if t:
            out=self.run(t)
            assert not out,out
    def check(self,ms):
        out=self.run("(set-option :timeout %d)\n(check-sat)"%max(1,int(ms)))
        assert out in ("sat","unsat","unknown"),out
        return out
    def close(self):dctx(self.z)
def ass(x):return "(assert "+x+")"
def ors(xs):return "(or "+" ".join(xs)+")"
def lit(x):return str(int(x)) if x>=0 else "(- %d)"%(-int(x))
def lin(row):
    xs=["v%d"%k if row[k]==1 else "(- v%d)"%k for k in np.flatnonzero(row)]
    return "(+ "+" ".join(xs)+")" if len(xs)>1 else (xs or ["0"])[0]
pre="\n".join(["(set-logic QF_LIA)"]+
    ["(declare-const v%d Int)"%k for k in range(15)]+
    ["(define-fun d%d () Int %s)"%(r,lin(row)) for r,row in enumerate(D)])
def cut(sig):
    assert sig
    return ass(ors(["(>= d%d %s)"%(r,lit(1-k)) for r,k in sig]))
def value(S):
    out=S.run("(get-value ("+" ".join("v%d"%k for k in range(15))+"))")
    vals={int(k):int(x.replace("(- ","-").replace(")","")) for k,x in
          re.findall(r"\(v(\d+)\s+(-?\d+|\(-\s+\d+\))\)",out)}
    assert len(vals)==15 and max(map(abs,vals.values()))<10**13,out
    return np.array([vals[k] for k in range(15)],dtype=np.int64)
def transform(v,t):
    x=[0]*15
    for i,j in enumerate(t):x[j]=int(v[i])
    return tuple(x)

oracle=Solver(pre+"\n"+ass(ors(["(distinct v%d 0)"%k for k in range(15)])))
def simpler(v,end):
    upper=np.maximum(0,-D@v)
    for r in sorted(np.flatnonzero(upper),key=lambda j:-int(upper[j])):
        lo=0
        while lo<upper[r] and monotonic()<end:
            t=(lo+int(upper[r]))//2
            bound=upper.copy();bound[r]=t
            oracle.add("(push)\n"+"\n".join(ass("(>= d%d %s)"%(j,lit(-k))) for j,k in enumerate(bound)))
            try:
                ans=oracle.check(min(350,1000*(end-monotonic())))
                if ans=="sat":
                    v=value(oracle)
                    upper=np.maximum(0,-D@v)
                    assert np.all(upper<=bound) and v.any()
                elif ans=="unsat":lo=t+1
                else:break
            finally:oracle.add("(pop)")
    return v

extras=set()
extracuts=set()
used=set(i for i,sig in enumerate(minreq) if len(sig)<=4)
m1=M1[mins];m2=M2[mins]
def mask(flags):return np.uint64(sum(1<<int(i) for i in np.flatnonzero(flags)))
stats=Counter()
def probe(p,sign,end):
    peak="v%d"%p if sign==1 else "(- v%d)"%p
    lines=[pre,ass("(>= %s 1)"%peak)]
    for k in range(15):
        lines.extend([ass("(<= v%d %s)"%(k,peak)),ass("(>= v%d (- %s))"%(k,peak))])
    lines.extend(cut(minreq[i]) for i in sorted(used))
    lines.extend(cut(s) for s in sorted(extracuts))
    S=Solver("\n".join(lines))
    try:
        while monotonic()<end:
            ans=S.check(1000*(end-monotonic()))
            if ans!="sat":return ans
            v=value(S);sl=np.maximum(0,-D@v)
            a,b=mask(sl>=1),mask(sl>=2)
            hits=np.flatnonzero(((m1&a)==m1)&((m2&b)==m2))
            if len(hits):
                ids=sorted(map(int,hits),key=lambda i:(len(minreq[i]),i))[:96]
                assert not used.intersection(ids)
                used.update(ids)
                S.add("\n".join(cut(minreq[i]) for i in ids))
                stats["indicator batches"]+=1
                continue
            w=simpler(v,min(end,monotonic()+1.5))
            assert w.any() and np.all(D@w+sl>=0)
            news=set()
            for t in syms:
                x=transform(w,t)
                for obj in (x,tuple(-j for j in x)):
                    extras.add(obj)
                    news.add(req(D@np.array(obj,dtype=np.int64)))
            assert req(D@w) not in extracuts
            new=news-extracuts
            extracuts.update(new)
            S.add("\n".join(cut(s) for s in sorted(new)))
            stats["nonindicator seed orbits"]+=1
            if stats["nonindicator seed orbits"]<=4:
                print("additional neighbor orbit seed",tuple(map(int,w)),flush=True)
        return "unknown"
    finally:S.close()

classes=[(p,sign) for p in pivotreps for sign in (-1,1)]
results={}
for i,(p,sign) in enumerate(classes):
    end=monotonic()+max(0,deadline-monotonic())/(len(classes)-i)
    results[p,sign]=probe(p,sign,end)
    print("pivot",p,sign,results[p,sign],"used indicator signatures",len(used),
          "extra signed moves",len(extras),"seconds",round(monotonic()-start,1),flush=True)
oracle.close()

# This symmetric finite subset, not the whole input catalog, suffices if all
# eight unbounded probes were UNSAT. Encode the orbit representatives for replay.
basis=set(extras)
for i in used:
    for t in syms:
        x=transform(W[mins[i]],t)
        basis.update((x,tuple(-j for j in x)))
def rep(v):
    return min(u for t in syms for x in [transform(v,t)] for u in (x,tuple(-a for a in x)))
reps=sorted({rep(v) for v in basis})
raw="\n".join(",".join(map(str,v)) for v in reps).encode()
compressed=base64.b85encode(zlib.compress(raw,9)).decode()
print("unbounded probes",dict(Counter(results.values())),"basis moves",len(basis),
      "orbit reps",len(reps),"max entry",max(abs(x) for v in basis for x in v),
      "diagnostics",dict(stats),"sha256 of reps",hashlib.sha256(raw).hexdigest(),flush=True)
if len(compressed)<18000:print("zlib/base85 orbit reps",compressed,flush=True)
if all(s=="unsat" for s in results.values()):
    print("Reduction certified: every rank-seven noncollinear base-three fiber is a translate of",
          "{0,u,v} for two distinct moves in this finite basis. Scale-15 tests on these pairs remain.")
```
