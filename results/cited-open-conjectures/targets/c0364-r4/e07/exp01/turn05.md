```python
import ctypes as C, ctypes.util, itertools, math, re, time
from collections import Counter
import numpy as np
import sympy as sp

start = time.monotonic()
V = [(i,j) for j in range(9) for i in range(j+1)]
vi = {v:k for k,v in enumerate(V)}
I = [k for k,(i,j) in enumerate(V) if 0<i<j<8]
coords = [V[i] for i in I]
rows = []
for (a,b),(c,d) in [((0,1),(1,1)), ((1,1),(1,0)), ((1,0),(0,-1))]:
    for i,j in V:
        pts = [(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in pts):
            r = np.zeros(45,dtype=np.int64)
            for v,t in zip(pts,(-1,1,1,-1)): r[vi[v]] = t
            rows.append(r)
R = np.array(rows)
D = R[:,I]
lib = C.CDLL(ctypes.util.find_library("z3"))
P = C.c_void_p
def sig(n,args,res):
    f = getattr(lib,n); f.argtypes=args; f.restype=res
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
def ls(p,n): return [p+str(i) for i in range(n)]
def dec(v,t): return "".join("(declare-const %s %s)"%(x,t) for x in v)
def ass(x): return "(assert "+x+")"
def many(op,xs,empty):
    xs=list(xs)
    return empty if not xs else xs[0] if len(xs)==1 else "("+op+" "+" ".join(xs)+")"
def Or(xs): return many("or",xs,"false")
def And(xs): return many("and",xs,"true")
def dot(a,vs):
    return many("+",(vs[i] if a[i]==1 else "(- %s)"%vs[i] if a[i]==-1
                     else "(* %d %s)"%(a[i],vs[i]) for i in np.flatnonzero(a)),"0")
def bits(k):
    while k:
        v=k&-k; yield v.bit_length()-1; k-=v

S=ls("s",84); B=ls("b",84)
base=dec(S,"Int")+dec(B,"Bool")
for s,b in zip(S,B):
    base+=ass("(>= %s 0)"%s)+ass("(= %s (> %s 0))"%(b,s))
eqs=[]
for i in I:
    ix=np.flatnonzero(R[:,i]==1)
    local=[]
    for v in sp.Matrix(R[ix].T).nullspace():
        v=v*sp.ilcm(*(t.q for t in v))
        vals=np.array(v,dtype=np.int64).ravel()
        r=np.zeros(84,dtype=np.int64); r[ix]=vals
        eqs.append(r); local.append(vals); base+=ass("(= %s 0)"%dot(r,S))
    # Redundant Boolean consequences of the two balance equations.
    L=sp.Matrix(np.array(local))
    assert L.shape==(2,6)
    allowed={0}
    for size in (1,2,3):
        for ix2 in itertools.combinations(range(6),size):
            ns=L[:,list(ix2)].nullspace()
            if len(ns)==1 and (all(t>0 for t in ns[0]) or all(t<0 for t in ns[0])):
                ray=sum(1<<j for j in ix2)
                allowed |= {a|ray for a in allowed}
    for mask in set(range(64))-allowed:
        base+=ass(Or("(not %s)"%B[j] if mask>>k&1 else B[j] for k,j in enumerate(ix)))
M=sp.Matrix(R[:,3:]); piv=list(M.T.rref()[1]); inv=M[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv)
assert sp.Matrix(np.array(eqs)).rank()==42 and not np.any(np.array(eqs)@R)
inv=np.array(inv,dtype=np.int64)
def boundary(s):
    h=np.r_[np.zeros(3,dtype=np.int64),inv@s[piv]]
    assert np.array_equal(R@h,s)
    def edge(path):return tuple(map(int,np.diff([h[vi[v]] for v in path])))
    a=edge([(0,j) for j in range(9)]); b=edge([(i,8) for i in range(9)])
    c=edge([(j,j) for j in range(9)])
    x=max(0,-min(a)); y=max(0,-min(b),-min(c)-x)
    parts=tuple(tuple(v+k for v in t) for t,k in [(a,x),(b,y),(c,x+y)])
    assert all(min(t)>=0 and all(f>=g for f,g in zip(t,t[1:])) for t in parts)
    return parts,h

def offset_solver(s):
    z=Z(); u=ls("u",21)
    z.cmd(dec(u,"Int")+"".join(ass("(>= %s %d)"%(dot(r,u),-t)) for r,t in zip(D,s)))
    return z,u
def stretch(s):
    laws={0,1}
    for m in range(2,22):
        pred=[2*m+1,math.comb(m+2,2)]
        z,u=offset_solver(m*s); count=0
        try:
            while True:
                st=z.check(6000)
                if st!="sat":break
                w=z.vals(u); assert min(m*s+D@w)>=0
                count+=1
                z.cmd(ass(Or("(distinct %s %d)"%(a,b) for a,b in zip(u,w))))
            print("scale",m,"exact" if st=="unsat" else "at least",count,flush=True)
            if st!="unsat":return
            laws={i for i in laws if count==pred[i]}
            if not laws:return
        finally:z.close()

# Unit-slack certificates from *every* signed projected indicator, not just
# small connected patches. Pair rows need no positivity assumption when
# their deficit is <=2, since each incident original row has slack >=1.
half=((np.arange(1024)[:,None]>>np.arange(10))&1).astype(np.int8)
def library(A,zero,pos,neg):
    left=half@A[:,:10].T.astype(np.int8)
    right=half@A[:,10:].T.astype(np.int8)
    keys={}
    for j in range(1024):
        F=left+right[j]
        for sg in (-1,1):
            X=F if sg==1 else -F
            good=(X[:,zero].min(axis=1)>=-1)&(X[:,pos].min(axis=1)+X[:,neg].min(axis=1)>=-2)
            if j==0:good[0]=False
            ix=np.flatnonzero(good)
            packed=np.packbits(X[ix][:,zero]<0,axis=1,bitorder="little")
            for i,buf in zip(ix,packed):
                keys.setdefault(int.from_bytes(buf.tobytes(),"little"),sg*((j<<10)+int(i)))
    return keys
def choose(keys,limit):
    groups={}; ans=[]
    for k in sorted(keys,key=lambda a:(a.bit_count(),a)):
        if not k:return [0]
        if any((t&k)==t for i in bits(k) for t in groups.get(i,())):continue
        groups.setdefault((k&-k).bit_length()-1,[]).append(k)
        ans.append(k)
        if len(ans)==limit:break
    return ans

def run(p,budget):
    t0=time.monotonic(); rem=[k for k in range(21) if k!=p]
    A=D[:,rem]; b=D[:,p]; pos=np.flatnonzero(b==1); neg=np.flatnonzero(b==-1)
    zero=np.flatnonzero(b==0)
    # Near the boundary some rhombi having p as an acute corner are absent.
    assert len(pos)==6 and len(neg)>0 and len(zero)+len(pos)+len(neg)==84
    E=np.vstack((A[zero],(A[pos,None,:]+A[None,neg,:]).reshape(-1,20)))
    expr=[S[i] for i in zero]+["(+ %s %s)"%(S[i],S[j]) for i in pos for j in neg]
    minimum=np.r_[np.zeros(len(zero),int),np.full(len(pos)*len(neg),2)]
    def unitcut(k):return ass(Or("(not %s)"%B[zero[i]] for i in bits(k)))
    def liftcut(w):
        req=-E@w
        return ass(Or("(< %s %d)"%(expr[i],req[i]) for i in np.flatnonzero(req>minimum)))
    keys=library(A,zero,pos,neg)
    selected=choose(keys,4500)
    keylist=list(keys)
    low=np.array([k&((1<<64)-1) for k in keylist],dtype=np.uint64)
    high=np.array([k>>64 for k in keylist],dtype=np.uint64)
    print("pivot",coords[p],"incident +/-",len(pos),len(neg),"unit blocker keys",len(keys),
          "initial irredundant blockers",len(selected),flush=True)
    txt=base+"".join(ass(B[i]) for i in np.flatnonzero(b))
    for ix in (pos,neg):
        txt+=ass(Or("(= %s 1)"%S[i] for i in ix))
    txt+="".join(unitcut(k) for k in selected)
    # K/R e_p is described by tight rows in 'zero'. In this quotient,
    # demand a line, or two independent directions v+y and v-y.
    y=ls("y",20); v=ls("v",20)
    txt+=dec(y,"Real")+dec(v,"Real")
    txt+="".join(ass("(<= (- 1) %s 1)"%t) for t in y)+ass(Or("(= %s 1)"%t for t in y))
    for i in zero:
        a=dot(A[i],v); t=dot(A[i],y)
        txt+=ass(Or([B[i],And(["(>= %s %s)"%(a,t),"(>= %s (- %s))"%(a,t)])]))
    txt+=ass(Or([And("(= %s 0)"%x for x in v)]+[
        And(["(= %s 0)"%t,Or(["(>= %s 1)"%a,"(<= %s (- 1))"%a])]) for t,a in zip(y,v)]))
    z=Z(); stats=Counter()
    try:
        z.cmd(txt)
        while time.monotonic()-t0<budget:
            st=z.check(1000*(budget-(time.monotonic()-t0)))
            if st!="sat":stats[st]+=1;break
            s=z.vals(S); parts,h=boundary(s); stats["realizable models"]+=1
            absent=sum(1<<j for j,i in enumerate(zero) if not s[i])
            lo=np.uint64(absent&((1<<64)-1)); hi=np.uint64(absent>>64)
            hits=np.flatnonzero(((low&lo)==0)&((high&hi)==0))[:128]
            def verify(w):
                u=np.zeros(21,dtype=np.int64); u[rem]=w
                r=s+D@u
                u[p]=max(-r[pos])
                assert np.any(w) and min(s+D@u)>=0
                return u
            if len(hits):
                for i in hits:
                    code=keys[keylist[i]]
                    w=np.array([(abs(code)>>j)&1 for j in range(20)])*int(np.sign(code))
                    verify(w)
                z.cmd("".join(unitcut(keylist[i]) for i in hits))
                stats["dynamic unit blockers"]+=len(hits);continue
            ou,us=offset_solver(s)
            try:
                ou.cmd(ass(Or("(distinct %s 0)"%us[j] for j in rem)))
                res=ou.check(6000)
                if res=="unknown":stats["offset unknown"]+=1;break
                if res=="unsat":
                    e=np.eye(21,dtype=int)[p]
                    assert min(s+D@e)>=0 and min(s-D@e)>=0
                    assert min(s+2*D@e)<0 and min(s-2*D@e)<0
                    print("EXHAUSTIVE BASE",parts,"normalized hive",h.tolist(),
                          "offsets",[-e.tolist()[p],0,1],"times unit coordinate",p,flush=True)
                    stretch(s);stats["base exhausted"]+=1;break
                w=ou.vals(us)[rem];verify(w)
            finally:ou.close()
            z.cmd(liftcut(w));stats["general lift blockers"]+=1
    finally:z.close()
    print("outcome",coords[p],dict(stats),"seconds",round(time.monotonic()-t0,2),flush=True)
    return stats
reps={}
for p,(i,j) in enumerate(coords):reps.setdefault(tuple(sorted((i,j-i,8-j))),p)
for p in reps.values():
    stats=run(p,48)
    if stats["base exhausted"]:break
print("total seconds",round(time.monotonic()-start,2))
```
