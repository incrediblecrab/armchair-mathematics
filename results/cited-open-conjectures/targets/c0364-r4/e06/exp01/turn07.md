```python
# Reduce the remaining pair search: can a noncollinear base-three fiber
# have a vertex with NO signed indicator neighbor? If not, its three-vertex
# indicator graph is connected, so two indicator steps share an anchor.
import ctypes as C
from ctypes.util import find_library
from itertools import permutations
from collections import Counter
from fractions import Fraction
from time import monotonic
import re
import numpy as np

start=monotonic()
deadline=start+254
nodes=[(i,j) for j in range(8) for i in range(j+1)]
idx={v:k for k,v in enumerate(nodes)}
inside=[(i,j) for i,j in nodes if 0<i<j<7]
I=[idx[v] for v in inside]
R=[]
for j in range(7):
    for i in range(j):
        R.append(tuple(idx[v] for v in ((i,j),(i+1,j+1),(i+1,j),(i,j+1))))
    for i in range(1,j+1):
        R.append(tuple(idx[v] for v in ((i,j),(i-1,j),(i-1,j-1),(i,j+1))))
        R.append(tuple(idx[v] for v in ((i,j),(i,j+1),(i-1,j),(i+1,j+1))))
F=np.zeros((63,36),dtype=np.int64)
for r,(a,b,c,d) in enumerate(R):
    F[r,[a,b]]=1;F[r,[c,d]]=-1
D=F[:,I]
edgeid={frozenset((a,b)):r for r,(a,b,c,d) in enumerate(R)}
eqs=[]
for i,j in inside:
    rs=[edgeid[frozenset((idx[i,j],idx[i+x,j+y]))]
        for x,y in ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))]
    for a,b,c,d in ((rs[0],rs[1],rs[3],rs[4]),(rs[1],rs[2],rs[4],rs[5])):
        assert np.array_equal(F[a]+F[b],F[c]+F[d])
        eqs.append((a,b,c,d))
syms=[]
for perm in permutations(range(3)):
    t=[]
    for i,j in inside:
        b=(i,j-i,7-j)
        x,y,z=(b[k] for k in perm)
        t.append(inside.index((x,x+y)))
    syms.append(t)
pivots=sorted({min(t[p] for t in syms) for p in range(15)})

B=((np.arange(1,1<<15)[:,None]>>np.arange(15))&1).astype(np.int8)
W=np.vstack((B,-B));DW=W@D.astype(np.int8).T
def pack(rows):
    return np.packbits(np.pad(rows,((0,0),(0,1))),axis=1,bitorder="little").copy().view("<u8").ravel()
M1,M2=pack(DW<=-1),pack(DW<=-2)
covered=np.zeros(len(W),dtype=bool)
mins=[]
for i in np.argsort(np.maximum(0,-DW).sum(axis=1),kind="stable"):
    if not covered[i]:
        mins.append(int(i))
        covered|=((M1&M1[i])==M1[i])&((M2&M2[i])==M2[i])
assert len(mins)==4101 and covered.all()
def req(row):
    return tuple((int(r),int(-row[r])) for r in np.flatnonzero(row<0))
sigs=[req(DW[i]) for i in mins]
m1,m2=M1[mins],M2[mins]
def mask(flags):return np.uint64(sum(1<<int(i) for i in np.flatnonzero(flags)))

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
            out=self.run(t);assert not out,out
    def check(self,ms):
        out=self.run("(set-option :timeout %d)\n(check-sat)"%max(1,int(ms)))
        assert out in ("sat","unsat","unknown"),out
        return out
    def close(self):dctx(self.z)
def num(x):
    if isinstance(x,str):return Fraction(x)
    if x[0]=="-":return -num(x[1])
    assert x[0]=="/",x
    return num(x[1])/num(x[2])
def vals(S,names):
    tokens=re.findall(r"\(|\)|[^\s()]+",S.run("(get-value ("+" ".join(names)+"))"))
    stack=[[]]
    for t in tokens:
        if t=="(":stack.append([])
        elif t==")":
            a=stack.pop();stack[-1].append(a)
        else:stack[-1].append(t)
    v={k:num(x) for k,x in stack[0][0]}
    return [v[k] for k in names]
def ivals(S,names):
    a=vals(S,names);assert all(x.denominator==1 and abs(x)<10**12 for x in a)
    return np.array([int(x) for x in a],dtype=np.int64)
def lit(x):return str(int(x)) if x>=0 else "(- %d)"%(-int(x))
def ass(t):return "(assert "+t+")"
def ors(ts):return "(or "+" ".join(ts)+")"
def lin(row,names):
    terms=[names[k] if row[k]==1 else "(- %s)"%names[k] for k in np.flatnonzero(row)]
    return "(+ "+" ".join(terms)+")" if len(terms)>1 else (terms or ["0"])[0]
def decl(names,typ):
    return ["(declare-const %s %s)"%(v,typ) for v in names]
ss=["s%d"%k for k in range(63)]
vs=["v%d"%k for k in range(15)]
ws=["w%d"%k for k in range(15)]
ds=["d%d"%k for k in range(63)]
zero=np.zeros(15,dtype=np.int64)
def exclude(w):
    return ass(ors(["(distinct %s %s)"%(k,lit(v)) for k,v in zip(ws,w)]))
def block(reqs):
    assert reqs
    return ass(ors(["(<= s%d %d)"%(r,k-1) for r,k in reqs]))
def above(caps):
    assert caps
    return ass(ors(["(>= s%d %d)"%(r,k+1) for r,k in caps]))
oracle=Solver("\n".join(["(set-logic QF_LIA)"]+decl(ws,"Int")+
                        ["(define-fun %s () Int %s)"%(ds[r],lin(row,ws)) for r,row in enumerate(D)]))
def bounded(caps):
    return "\n".join(ass("(>= d%d %s)"%(r,lit(-v))) for r,v in caps)
def enumerate_moves(caps,end,stop=None):
    oracle.add("(push)\n"+bounded(caps))
    got=[]
    try:
        while monotonic()<end:
            ans=oracle.check(min(2200,1000*(end-monotonic())))
            if ans!="sat":return ans,got
            w=ivals(oracle,ws)
            assert all(int(D[r]@w)+v>=0 for r,v in caps)
            got.append(w)
            if stop and len(got)>=stop:return "enough",got
            oracle.add(exclude(w))
        return "unknown",got
    finally:oracle.add("(pop)")

# A downward box certifies absence of a noncollinear triple whenever ALL
# displacements under its caps lie on one fixed line, independently of s.
def line_formula(moves):
    u=next((x for x in moves if x.any()),None)
    if u is None:return exclude(zero)
    p=int(np.flatnonzero(u)[0])
    if not all(np.array_equal(x*u[p],u*x[p]) for x in moves):return None
    return ass(ors(["(distinct (* %s %s) (* %s %s))"%(lit(u[p]),ws[k],lit(u[k]),ws[p])
                    for k in range(15) if k!=p]))
def shrink_down(caps,line,end):
    caps=dict(caps)
    oracle.add("(push)\n"+line)
    try:
        order=sorted(caps,key=lambda r:(-caps[r],r))
        for r in order:
            if monotonic()>=end:break
            old=caps.pop(r)
            oracle.add("(push)\n"+bounded(caps.items()))
            ans=oracle.check(min(150,1000*(end-monotonic())))
            oracle.add("(pop)")
            if ans!="unsat":caps[r]=old
    finally:oracle.add("(pop)")
    return tuple(sorted(caps.items()))

def recover(sl):
    f=[None]*36
    for v in ((0,0),(0,1),(1,1)):f[idx[v]]=0
    while None in f:
        progress=False
        for r,verts in enumerate(R):
            miss=[k for k in verts if f[k] is None]
            if len(miss)==1:
                k=miss[0]
                f[k]=int(F[r,k])*(int(sl[r])-sum(int(F[r,v])*f[v] for v in verts if v!=k))
                progress=True
        assert progress
    assert np.array_equal(F@np.array(f),sl)
    paths=[[idx[0,j] for j in range(8)],[idx[i,7] for i in range(8)],[idx[j,j] for j in range(8)]]
    def parts():return tuple(tuple(f[v]-f[u] for u,v in zip(path,path[1:])) for path in paths)
    l,m,n=parts();a=max(0,-min(l),-min(n));b=max(0,-min(m))
    f=[x+a*j+b*i for x,(i,j) in zip(f,nodes)]
    triple=parts()
    assert all(x[-1]>=0 and all(a>=b for a,b in zip(x,x[1:])) for x in triple)
    return triple,np.array([f[k] for k in I],dtype=np.int64)

used={i for i,sig in enumerate(sigs) if len(sig)<=7}
uppercuts=set();lowercuts=set()
stats=Counter()
def probe(p,sign,end):
    typ="Real"
    def build():
        lines=["(set-logic QF_L%s)"%("RA" if typ=="Real" else "IA")]+decl(ss+vs,typ)
        lines += [ass("(>= %s 0)"%s) for s in ss]
        lines += [ass("(= (+ s%d s%d) (+ s%d s%d))"%t) for t in eqs]
        lines += [ass("(>= (+ %s %s) 0)"%(s,lin(row,vs))) for s,row in zip(ss,D)]
        peak=vs[p] if sign==1 else "(- %s)"%vs[p]
        lines += [ass("(>= %s 1)"%peak)]
        for k in vs:lines += [ass("(<= %s %s)"%(k,peak)),ass("(>= %s (- %s))"%(k,peak))]
        lines.extend(block(sigs[i]) for i in sorted(used))
        lines.extend(block(c) for c in sorted(uppercuts))
        lines.extend(above(c) for c in sorted(lowercuts))
        return Solver("\n".join(lines))
    Q=build()
    try:
        while monotonic()<end:
            ans=Q.check(1000*(end-monotonic()))
            if ans!="sat":return ans
            sr=vals(Q,ss)
            sl=np.array([-((-v.numerator)//v.denominator) for v in sr],dtype=np.int64)
            a,b=mask(sl>=1),mask(sl>=2)
            hits=np.flatnonzero(((m1&a)==m1)&((m2&b)==m2))
            if len(hits):
                ids=sorted(map(int,hits),key=lambda i:(len(sigs[i]),i))[:96]
                assert not used.intersection(ids)
                used.update(ids);Q.add("\n".join(block(sigs[i]) for i in ids))
                stats["indicator batches"]+=1
                continue
            caps=list(enumerate(map(int,sl)))
            ans,moves=enumerate_moves(caps,end,stop=8)
            nz=[w for w in moves if w.any()]
            if len(nz)>=3:
                # Any three distinct nonzero feasible displacements at A
                # contradict exact base count three. Choose a cheap triple.
                from itertools import combinations
                best=None
                for tr in combinations(nz,3):
                    need=np.maximum.reduce([np.maximum(0,-D@w) for w in tr])
                    rs=tuple((int(r),int(need[r])) for r in np.flatnonzero(need))
                    score=(len(rs),sum(k for r,k in rs),rs)
                    if best is None or score<best:best=score
                cl=best[2]
                assert cl not in uppercuts and all(sr[r]>k-1 for r,k in cl)
                uppercuts.add(cl);Q.add(block(cl));stats["fourth-hive cuts"]+=1
                continue
            if ans!="unsat":return "oracle timeout"
            assert any(not w.any() for w in moves)
            line=line_formula(moves)
            if line is not None:
                cl=shrink_down(caps,line,end)
                assert cl not in lowercuts
                lowercuts.add(cl);Q.add(above(cl));stats["collinear-box cuts"]+=1
                continue
            assert len(moves)==3
            if typ=="Real":
                Q.close();typ="Int";Q=build();stats["integer restarts"]+=1
                continue
            triple,anchor=recover(sl)
            base=sorted(tuple(map(int,anchor+w)) for w in moves)
            print("GENUINE isolated-indicator vertex",tuple(map(int,anchor)),"partitions",triple,
                  "ordered base",base,"pivot",p,sign,flush=True)
            x,z=nz
            for m in [15]+list(range(2,15)):
                ans,got=enumerate_moves(list(enumerate(map(int,m*sl))),deadline)
                if ans!="unsat":return "stretched enumeration incomplete"
                expect={tuple(i*x+j*z) for i in range(m+1) for j in range(m+1-i)}
                actual={tuple(w) for w in got}
                assert expect<=actual
                ex=actual-expect
                if m==15:
                    print("H(15)",len(actual),"outside",len(ex),flush=True)
                    if not ex:return "indicator reduction fails, triangular fiber"
                    saved=(len(actual),min(ex))
                elif ex:
                    print("COUNTEREXAMPLE first failing scale",m,"exact H",len(actual),
                          "outside hive",tuple(map(int,m*anchor+np.array(min(ex)))),flush=True)
                    return "counterexample"
            print("COUNTEREXAMPLE first failing scale 15 exact H",saved[0],"outside hive",
                  tuple(map(int,15*anchor+np.array(saved[1]))),flush=True)
            return "counterexample"
        return "unknown"
    finally:Q.close()

classes=[(p,sign) for p in pivots for sign in (-1,1)]
results={}
for i,(p,sign) in enumerate(classes):
    end=monotonic()+max(0,deadline-monotonic())/(len(classes)-i)
    ans=probe(p,sign,end);results[p,sign]=ans
    print("pivot",p,inside[p],sign,ans,"indicator cuts",len(used),"diagnostics",dict(stats),
          "elapsed",round(monotonic()-start,1),flush=True)
    if ans.startswith("indicator reduction fails") or "counterexample" in ans:break
oracle.close()
print("pivot results",dict(Counter(results.values())),"globally reusable cuts",
      len(used),len(uppercuts),len(lowercuts),flush=True)
if len(results)==8 and all(v=="unsat" for v in results.values()):
    print("Every noncollinear base-three rank-seven fiber has two signed indicator edges sharing a vertex.")
```
