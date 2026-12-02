```python
import ctypes as C, ctypes.util, hashlib, itertools as it, json, pathlib, re, tempfile, time
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
from sympy import Matrix

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8interval_",dir=".")).resolve()
print("audit directory",work,flush=True)

# Two independent unbounded parameters: the seven prefix deficits are
# t everywhere and t+s on one proper contiguous interval, t,s >= 1.
V=[(i,j) for j in range(9) for i in range(j+1)]
ix={p:k for k,p in enumerate(V)}
ii=[ix[i,j] for i,j in V if 0<i<j<8]
D=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            r=[0]*45
            for p,k in zip(P,(1,1,-1,-1)): r[ix[p]]=k
            D.append(r)
D=np.array(D,dtype=np.int64); A=D[:,ii].copy()
sides=[[ix[0,j] for j in range(9)],[ix[j,8] for j in range(9)],[ix[j,j] for j in range(9)]]
def bd(g,delta):
    l,m=[np.r_[np.cumsum(x[::-1])[::-1],0] for x in g.reshape(2,7)]
    return np.array([l,m,l+m+np.diff(np.r_[0,-delta,0])])
def cart(g):
    l,m,_=bd(g,np.zeros(7,dtype=int))
    L=np.r_[0,l.cumsum()]; M=np.r_[0,m.cumsum()]
    return np.array([L[j]+M[i] for i,j in V])
def checkhs(hs,B):
    assert hs.shape==(4,45) and len({tuple(h[ii]) for h in hs})==4
    assert np.min(hs@D.T)>=0
    for side,b in zip(sides,B):
        assert np.all(np.diff(hs[:,side],axis=1)==b)

def horns():
    rows=[]
    for r in range(1,8):
        sh={tuple(s[i]-i for i in reversed(range(r))):s for s in it.combinations(range(8),r)}
        for l,I in sh.items():
            for n,K in sh.items():
                if any(a>b for a,b in zip(l,n)): continue
                cells=[(i,j) for i in range(r) for j in range(n[i],l[i],-1)]
                g=[[0]*10 for _ in range(r)]; u=[0]*r; cnt=Counter()
                def visit(e):
                    if e==len(cells):
                        cnt[tuple(u)]+=1
                        return
                    i,j=cells[e]
                    for q in range(1+(g[i-1][j] if i else 0),min(i+1,g[i][j+1] or r)+1):
                        if u[q-1]>=8-r or (q>1 and u[q-2]<=u[q-1]): continue
                        g[i][j]=q; u[q-1]+=1; visit(e+1); u[q-1]-=1; g[i][j]=0
                visit(0)
                for m,c in cnt.items():
                    if c==1:
                        h=np.zeros(24,dtype=np.int64)
                        h[list(I)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=horns()
assert len(H)==8499
G=np.column_stack([bd(e,np.zeros(7,dtype=int)).ravel() for e in np.eye(14,dtype=int)])
Bdef=np.column_stack([bd(np.zeros(14,dtype=int),e).ravel() for e in np.eye(7,dtype=int)])
Cmat=np.array([D@cart(e) for e in np.eye(14,dtype=int)]).T
assert np.min(Cmat)>=0 and np.min(H@G)>=0
outgap=np.zeros((7,24),dtype=int)
for j in range(7): outgap[j,16+j:18+j]=[1,-1]
def minimal(rows):
    # Componentwise implication is valid on nonnegative g,t,s, and
    # separately on every nonnegative difference of these parameters.
    u=np.unique(rows,axis=0)
    u=u[np.argsort(u.sum(axis=1),kind="stable")]
    out=np.empty_like(u); n=0
    for r in u:
        if n and np.any(np.all(out[:n]<=r,axis=1)): continue
        out[n]=r; n+=1
    return out[:n].copy()

# Start with the one-shell seeds, but always check residual feasibility
# at the actual two-parameter boundary. No count is inferred by scaling.
Z=[]
for m in range(64):
    miss=[0,1]
    for j in range(2,8): miss.append(j if m>>(j-2)&1 else miss[-1])
    Z.append([int(1<=j<=7 and i>=miss[j]) for i,j in V])
Z=np.array(Z,dtype=int)
gs=((np.arange(1<<14)[:,None]>>np.arange(14))&1).astype(np.int16)
cap=gs@Cmat.T.astype(np.int16)
ok=np.stack([np.all(cap>=r,axis=1) for r in Z@D.T],axis=1)
count=ok.sum(axis=1)
old=[]; bank=[]
for m in np.flatnonzero(count>=4):
    if any(count[m^(1<<j)]>=4 for j in np.flatnonzero(gs[m])): continue
    g=gs[m].astype(int); F=np.flatnonzero(ok[m])[:4]
    checkhs(cart(g)-Z[F],bd(g,np.ones(7,dtype=int)))
    old.append(np.r_[g,1,0]); bank.append([int(m),F.tolist()])
assert len(old)==365
(work/"base-seeds.json").write_text(json.dumps(bank))

lib=C.CDLL(ctypes.util.find_library("z3")); ptr=C.c_void_p
def fn(n,r,*a):
    f=getattr(lib,"Z3_"+n); f.restype=r; f.argtypes=list(a); return f
zc=fn("mk_config",ptr); zm=fn("mk_context",ptr,ptr); zd=fn("del_config",None,ptr)
zx=fn("del_context",None,ptr); ze=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
zp=fn("set_param_value",None,ptr,C.c_char_p,C.c_char_p)
class SMT:
    def __init__(self,ms,proof=False):
        c=zc()
        if proof: zp(c,b"proof",b"true")
        self.ctx=zm(c); zd(c); self.log=[]
        self.put(f"(set-option :timeout {ms})")
    def ev(self,cmd):
        text=ze(self.ctx,cmd.encode()).decode().strip()
        assert "(error" not in text,text[:400]
        return text
    def put(self,cmd):
        if cmd:
            assert not self.ev(cmd)
            self.log.append(cmd)
    def vals(self,ns):
        s=self.ev("(get-value ("+" ".join(ns)+"))")
        pairs=re.findall(r"\((\w+)\s+(-?\d+|\(-\s+\d+\))\)",s)
        assert [x for x,y in pairs]==ns
        return np.array([int(y if "(" not in y else "-"+y.split()[1][:-1]) for x,y in pairs],dtype=np.int64)
    def close(self): zx(self.ctx)
def op(o,xs,empty):
    xs=list(xs)
    return empty if not xs else xs[0] if len(xs)==1 else "("+o+" "+" ".join(xs)+")"
def num(k): return str(int(k)) if k>=0 else f"(- {-int(k)})"
def lin(r,n): return op("+",(x if k==1 else f"(* {num(k)} {x})" for k,x in zip(r,n) if k),"0")
def ass(s): return "(assert "+s+")"
def ge(x,b): return f"(>= {x} {num(b)})"
def decl(x): return f"(declare-const {x} Int)"
def define(x,s): return f"(define-fun {x} () Int {s})"
X=[f"x{i}" for i in range(14)]+["t","s"]
def fiber(B):
    base=np.zeros(45,dtype=int)
    for k,(b,side) in enumerate(zip(B,sides)):
        base[side]=np.r_[0,b.cumsum()]+(B[0].sum() if k==1 else 0)
    z=[f"y{i}" for i in range(21)]
    sm=SMT(3000)
    sm.put("\n".join([decl(x) for x in z]+[ass(ge(lin(r,z),-b)) for r,b in zip(A,D@base)]))
    hs=[]; st=""
    for _ in range(4):
        st=sm.ev("(check-sat)")
        if st!="sat": break
        v=sm.vals(z); h=base.copy(); h[ii]=v
        assert min(D@h)>=0 and all(np.any(h!=j) for j in hs)
        hs.append(h)
        sm.put(ass(op("or",(f"(distinct {x} {num(k)})" for x,k in zip(z,v)),"false")))
    replay="\n".join(sm.log)+"\n(check-sat)\n"; sm.close()
    return np.array(hs),st,replay
def rat(x):
    v=[Fraction(float(z)).limit_denominator(100000) for z in x]
    d=lcm(*(q.denominator for q in v))
    return np.array([int(q*d) for q in v],dtype=object)
def tangent(h):
    Z=np.flatnonzero(D@h==0); G=A[Z]; k=len(G)
    if not k: return [21,21,[],[0]*21,[]]
    res=linprog(np.r_[np.zeros(21),-np.ones(k)],A_ub=np.c_[-G,np.eye(k)],b_ub=np.zeros(k),
                bounds=[(None,None)]*21+[(0,1)]*k,method="highs")
    assert res.success
    x=rat(res.x[:21]); y=rat(-res.ineqlin.marginals); gx=G@x
    assert min(gx)>=0 and min(y)>=0 and not any(y@G) and all((gx==0)==(y>0))
    return [21-Matrix(G[gx==0]).rank(),21-Matrix(G).rank(),Z.tolist(),x.tolist(),y.tolist()]

results={}; claims=[]; survivor=None
intervals=sorted([(i,j) for i in range(7) for j in range(i,7) if (i,j)!=(0,6)],
                 key=lambda ij:(ij[1]-ij[0],abs(ij[0]+ij[1]-6),ij))
for a,b in intervals:
    if time.monotonic()>start+230: break
    off=np.zeros(7,dtype=int); off[a:b+1]=1
    M=np.column_stack((G,Bdef.sum(axis=1),Bdef@off))
    HC=H@M; W=outgap@M
    hard=HC[np.any(HC<0,axis=1)|((HC[:,14:]==0).all(axis=1))]
    strict=minimal(hard)
    residual=np.vstack((HC,W))
    R=minimal(residual[np.any(residual<0,axis=1)])
    # Nonnegative rows need no residual test once the parameter
    # differences are nonnegative. They still matter for strictness.
    assert not np.any((HC>=0).all(axis=1)&(HC[:,14:]==0).all(axis=1)&~(HC[:,:14]>0).any(axis=1))
    q=SMT(3800)
    q.put("\n".join([decl(x) for x in X]+[ass(ge(x,i>=14)) for i,x in enumerate(X)]))
    q.put("\n".join(ass(ge(lin(r,X),1)) for r in strict))
    q.put("\n".join(ass(ge(lin(r,X),0)) for r in W))
    rn=[f"r{i}" for i in range(len(R))]
    q.put("\n".join(define(n,lin(r,X)) for n,r in zip(rn,R)))
    lb=np.array([int(any(np.all(z<=r) for z in strict)) for r in R])
    for k,rows in enumerate((np.eye(16,dtype=int)[:7],np.eye(16,dtype=int)[7:14],W)):
        for j,r in enumerate(rows): q.put(define(f"d{k}_{j}",lin(r,X)))
        c=op("+",("(ite "+op("and",(f"(= d{k}_{v} 0)" for v in range(i,j+1)),"true")+" 1 0)"
                  for i in range(7) for j in range(i,7)),"0")
        q.put(define(f"c{k}",c)); q.put(ass(f"(<= c{k} 9)"))
    q.put(define("cost","(+ c0 c1 c2)"))
    def block(z):
        v=[ge(n,k) for i,(n,k) in enumerate(zip(X,z)) if k>int(i>=14)]
        v.extend(ge(n,k) for n,k,low in zip(rn,R@z,lb) if k>low)
        return ass("(not "+op("and",v,"true")+")")
    q.put("\n".join(block(z) for z in old))
    seeds=list(old); rec=[]; outcomes={}
    for label,con,budget in [("13","(= cost 13)",5.0),("low","(<= cost 12)",9.0)]:
        end=min(start+234,time.monotonic()+budget); nround=0; reason="budget"
        while time.monotonic()<end:
            q.put("(push)\n"+ass(con))
            st=q.ev("(check-sat)")
            if st!="sat":
                if st=="unsat":
                    script="\n".join(q.log)+"\n(check-sat)\n"
                    path=work/f"{a+1}-{b+1}-{label}.smt2"; path.write_text(script)
                    claims.append((path,script))
                q.put("(pop)"); reason=st; break
            v=q.vals(X); q.put("(pop)")
            B=(M@v).reshape(3,8)
            assert np.min(H@B.ravel())>=1 and np.all(np.diff(B,axis=1)<=0)
            assert not any(min(v-z)>=0 and np.all(R@(v-z)>=0) for z in seeds)
            hs,st,replay=fiber(B)
            if len(hs)!=4:
                ts=[tangent(h) for h in hs] if len(hs)==3 and st=="unsat" else []
                survivor=dict(B=B.tolist(),h=hs.tolist(),status=st,tangents=ts)
                (work/"fixed-fiber.smt2").write_text(replay)
                print("survivor",survivor,flush=True); reason="survivor"; break
            checkhs(hs,B)
            S=hs@D.T; z=v.copy()
            for k,r in enumerate(Cmat.T):
                idx=r>0
                take=min(int(z[k]),int(np.min(S[:,idx]//r[idx])) if np.any(idx) else int(z[k]))
                z[k]-=take; S-=take*r
            hs=hs-cart(v[:14])+cart(z[:14])
            checkhs(hs,(M@z).reshape(3,8))
            assert np.min(residual@z)>=0 and np.array_equal(hs@D.T,S)
            seeds.append(z); rec.append([z.tolist(),hs.tolist()])
            q.put(block(z)); nround+=1
        outcomes[label]=[reason,nround]
        if survivor: break
    q.close()
    tag=f"{a+1}-{b+1}"; results[tag]=outcomes
    (work/(tag+".json")).write_text(json.dumps(dict(R=R.tolist(),strict=strict.tolist(),seeds=rec,
                                       outcomes=outcomes),separators=(",",":")))
    print("extra-deficit interval",tag,"residual forms",len(R),"outcomes",outcomes,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if survivor: break

proofs=[]
for path,script in claims[:4]:
    if time.monotonic()>start+262: break
    q=SMT(7000,proof=True)
    q.put(script.rsplit("(check-sat)",1)[0].replace("(set-option :timeout 3800)",""))
    if q.ev("(check-sat)")=="unsat":
        proof=q.ev("(get-proof)").encode()
        assert len(proof)>20
        path.with_suffix(".z3proof").write_bytes(proof)
        proofs.append([path.stem,len(proof),hashlib.sha256(proof).hexdigest()])
    q.close()
(work/"summary.json").write_text(json.dumps(dict(results=results,proof_replays=proofs,survivor=survivor)))
print("complete two-parameter interval families",
      [k for k,v in results.items() if len(v)==2 and all(r[0]=="unsat" for r in v.values())],
      "proof-producing replays",proofs,flush=True)
```
