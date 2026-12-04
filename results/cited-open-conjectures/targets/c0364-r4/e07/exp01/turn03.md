```python
import ctypes as C, ctypes.util, itertools, math, re, time
from collections import Counter
import numpy as np
import sympy as sp

# Self-contained: no files from an earlier sandbox are needed.
start = time.monotonic()
n = 8
V = [(i,j) for j in range(9) for i in range(j+1)]
vi = {v:k for k,v in enumerate(V)}
I = [k for k,(i,j) in enumerate(V) if 0<i<j<8]
R = []
for (a,b),(c,d) in [((0,1),(1,1)),((1,1),(1,0)),((1,0),(0,-1))]:
    for i,j in V:
        pts = [(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(v in vi for v in pts):
            r = [0]*45
            for v,t in zip(pts,(-1,1,1,-1)): r[vi[v]] = t
            R.append(r)
R = np.array(R,dtype=np.int64)
D = R[:,I]
assert D.shape == (84,21)
perms = []
for p in itertools.permutations(range(3)):
    def rotate(v):
        i,j=v
        a=(i,j-i,8-j)
        return a[p[0]],8-a[p[2]]
    vp=[vi[rotate(v)] for v in V]
    idx={tuple(r):k for k,r in enumerate(R)}
    perms.append([idx[tuple(r[vp])] for r in R])
perms=np.array(perms)

lib=C.CDLL(ctypes.util.find_library("z3"))
def sig(n,args,res):
    f=getattr(lib,n); f.argtypes=args; f.restype=res
    return f
P=C.c_void_p
mkcfg=sig("Z3_mk_config",[],P); delcfg=sig("Z3_del_config",[P],None)
mkctx=sig("Z3_mk_context",[P],P); delctx=sig("Z3_del_context",[P],None)
ev=sig("Z3_eval_smtlib2_string",[P,C.c_char_p],C.c_char_p)
class Solver:
    def __init__(self):
        cfg=mkcfg(); self.ctx=mkctx(cfg); delcfg(cfg)
        self.cmd("(set-option :print-success false)")
    def cmd(self,txt):
        out=ev(self.ctx,txt.encode()).decode().strip()
        assert "(error " not in out,out[:500]
        return out
    def close(self): delctx(self.ctx)
    def check(self,ms):
        return self.cmd("(set-option :timeout %d)(check-sat)"%ms)
    def vals(self,vs):
        out=self.cmd("(get-value ("+" ".join(vs)+"))")
        nums=re.findall(r"\(\w+\s+(-?\d+|\(-\s+\d+\))\)",out)
        assert len(nums)==len(vs),out
        return np.array([int(t.replace("(","").replace(")","").replace(" ","")) for t in nums],dtype=np.int64)
def names(p,k): return [p+str(i) for i in range(k)]
def dec(vs,typ): return "".join("(declare-const %s %s)"%(v,typ) for v in vs)
def ass(x): return "(assert "+x+")"
def many(op,vs,empty):
    vs=list(vs)
    return empty if not vs else vs[0] if len(vs)==1 else "("+op+" "+" ".join(vs)+")"
def And(v): return many("and",v,"true")
def Or(v): return many("or",v,"false")
def dot(a,vs):
    return many("+",(vs[i] if a[i]==1 else "(- %s)"%vs[i] if a[i]==-1
                     else "(* %d %s)"%(a[i],vs[i]) for i in np.flatnonzero(a)),"0")

S=names("s",84); U=names("u",21)
base=dec(S,"Int")+"".join(ass("(>= %s 0)"%v) for v in S)
eqs=[]
for i in I:
    ix=np.flatnonzero(R[:,i]==1)
    assert len(ix)==6
    for v in sp.Matrix(R[ix].T).nullspace():
        v=v*sp.ilcm(*(t.q for t in v))
        a=np.zeros(84,dtype=np.int64); a[ix]=np.array(v,dtype=np.int64).ravel()
        eqs.append(a); base+=ass("(= %s 0)"%dot(a,S))
R0=sp.Matrix(R[:,3:]); piv=list(R0.T.rref()[1]); inv=R0[piv,:].inv()
assert len(piv)==42 and all(t.q==1 for t in inv)
assert sp.Matrix(np.array(eqs)).rank()==42 and not np.any(np.array(eqs)@R)
inv=np.array(inv,dtype=np.int64)
def reconstruct(s):
    h=np.r_[np.zeros(3,dtype=np.int64),inv@s[piv]]
    assert np.array_equal(R@h,s)
    return h
def bd(h):
    E=lambda pts:tuple(map(int,np.diff([h[vi[p]] for p in pts])))
    a=E([(0,j) for j in range(9)]); b=E([(i,8) for i in range(9)]); c=E([(j,j) for j in range(9)])
    x=max(0,-min(a)); y=max(0,-min(b),-min(c)-x)
    parts=tuple(tuple(v+k for v in p) for p,k in [(a,x),(b,y),(c,x+y)])
    assert all(min(p)>=0 and all(f>=g for f,g in zip(p,p[1:])) for p in parts)
    return parts

def needexpr(a): return And("(>= %s %d)"%(S[i],a[i]) for i in np.flatnonzero(a))
def cut(a): return ass(Or("(< %s %d)"%(S[i],a[i]) for i in np.flatnonzero(a)))
def orbitcut(a): return "".join(cut(np.array(b)) for b in sorted(set(map(tuple,a[perms]))))
coord=[V[t] for t in I]
adj=[set() for _ in I]
for i,(a,b) in enumerate(coord):
    for j,(c,d) in enumerate(coord):
        if (a-c,b-d) in {(0,1),(1,0),(1,1),(0,-1),(-1,0),(-1,-1)}: adj[i].add(j)
patches={(i,) for i in range(21)}
pool=[]
for size in range(1,6):
    for patch in sorted(patches):
        u=np.zeros(21,dtype=np.int64); u[list(patch)]=1
        for sign in (-1,1):
            v=sign*u; a=np.maximum(0,-D@v)
            pool.append((int(np.count_nonzero(a)),int(a.sum()),size,patch,sign,v,a))
    if size<5:
        patches={tuple(sorted((*p,j))) for p in patches for i in p for j in adj[i] if j not in p}
pool.sort(key=lambda t:t[:5])
def movefilter(kind,limit=420):
    txt=[]; ms=[]
    for i,(_,_,_,_,sg,v,a) in enumerate(pool[:limit]):
        expr=needexpr(a)
        if kind=="span" and sg<0:
            # Choose a minimum-sum base hive. This extra restriction is
            # used only for span, which is the same at every anchor.
            txt.append(ass("(not %s)"%expr))
        else:
            name="m"+str(i)
            txt.append("(define-fun %s () Bool %s)"%(name,expr))
            ms.append(name)
    return "".join(txt)+ass("((_ at-most 2) "+" ".join(ms)+")")

def projection(kind,p):
    k=len(p); txt=""
    if kind=="span":
        o=names("o",k); txt+=dec(o,"Real")
    for j in range(k+(kind=="span")):
        v=names("v%d_"%j,21); txt+=dec(v,"Real")
        for t,c in enumerate(p):
            x=(str(int(t==j)) if kind=="plane" else o[t] if t!=j else "(+ 1 %s)"%o[t])
            txt+=ass("(= %s %s)"%(v[c],x))
        op="=" if kind=="plane" else ">="
        for i,r in enumerate(D):
            txt+=ass(Or(["(> %s 0)"%S[i],"(%s %s 0)"%(op,dot(r,v))]))
    return txt
def block(u):
    return ass(Or("(distinct %s %d)"%(v,t) for v,t in zip(U,u)))
def offsets(s,stop,skipzero):
    z=Solver()
    try:
        z.cmd(dec(U,"Int")+"".join(ass("(>= %s %d)"%(dot(r,U),-t)) for r,t in zip(D,s)))
        if skipzero: z.cmd(block(np.zeros(21,dtype=int)))
        ans=[]
        while len(ans)<stop:
            st=z.check(7000)
            if st=="unsat":return ans,True
            if st!="sat":return ans,None
            v=z.vals(U)
            assert min(s+D@v)>=0 and not any(np.array_equal(v,w) for w in ans)
            ans.append(v); z.cmd(block(v))
        return ans,False
    finally: z.close()
def candidate(s,h,us):
    print("EXHAUSTIVE BASE boundary",bd(h),"normalized full hive",h.tolist(),
          "base offsets",[np.zeros(21,dtype=int).tolist()]+[u.tolist() for u in us],flush=True)
    laws={0,1}
    for m in range(2,22):
        pred=[2*m+1,math.comb(m+2,2)]
        zs,ex=offsets(m*s,max(pred[i] for i in laws)+1,False)
        if ex is None:
            print("stretch timeout",m,"lower bound",len(zs),flush=True); break
        laws={i for i in laws if len(zs)==pred[i] and ex}
        print("stretch",m,"exact" if ex else "lower bound",len(zs),"laws left",laws,flush=True)
        if not laws: break

cuts={}; certs=[]
tests=[("plane",(0,1)),("plane",(0,3)),("plane",(0,20)),
       ("span",(0,1,2)),("span",(0,3,7)),("span",(0,15,20))]
print("rank-eight exact slack equations",len(eqs),"unit-determinant reconstruction verified;",
      "connected signed moves in pool",len(pool),flush=True)
for kind,p in tests:
    z=Solver(); stats=Counter(); t0=time.monotonic()
    try:
        z.cmd(base+movefilter(kind)+projection(kind,p)+"".join(cuts.values()))
        while time.monotonic()-t0<36:
            ms=int(1000*(36-(time.monotonic()-t0)))
            if ms<100:break
            st=z.check(ms)
            if st!="sat":
                stats[st]+=1; break
            s=z.vals(S); h=reconstruct(s); stats["realizable models"]+=1
            avail=[t for t in pool if np.all(t[-1]<=s)]
            if len(avail)>=3:
                us=[t[-2] for t in avail[:3]]
            else:
                us,ex=offsets(s,3,True)
                if ex is None:stats["offset timeout"]+=1; break
                if ex:
                    candidate(s,h,us); stats["base exhausted"]+=1; break
            assert len({u.tobytes() for u in us})==3 and all(np.any(u) for u in us)
            a=np.maximum(0,np.max([-D@u for u in us],axis=0))
            assert np.all(a<=s)
            key=min(r.tobytes() for r in a[perms])
            assert key not in cuts
            cuts[key]=orbitcut(a); z.cmd(cuts[key])
            certs.append((bd(h),[u.tolist() for u in us],s.tolist()))
            stats["global offset cuts"]+=1
    finally:z.close()
    print(kind,p,[coord[i] for i in p],dict(stats),"seconds",round(time.monotonic()-t0,2),flush=True)
    if stats["base exhausted"]:break
print("global offset-cut orbits",len(cuts),"total seconds",round(time.monotonic()-start,2))
if certs:print("first replayable (boundary, offsets, anchor slacks)",certs[0])
```
