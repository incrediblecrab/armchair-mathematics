```python
import ctypes as C, ctypes.util, itertools as it, json, pathlib, re, tempfile, time
from collections import Counter
import numpy as np

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8root_",dir=".")).resolve()
print("audit directory",work,flush=True)

# Test the arbitrary-anchor hypothesis on the unbounded slice
# nu=lambda+mu-t(e1-e8), t>=1. A four-hive seed embeds into a
# boundary whenever the difference is LR-feasible. This gives three
# displacements from EVERY anchor, not merely from the embedded four.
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
assert A.shape==(84,21)
def boundary(g,t):
    l,m=[np.r_[np.cumsum(a[::-1])[::-1],0] for a in np.reshape(g,(2,7))]
    n=l+m
    n[0]-=t; n[-1]+=t
    return np.array([l,m,n])
def cart(g):
    l,m,_=boundary(g,0)
    L=np.r_[0,np.cumsum(l)]; M=np.r_[0,np.cumsum(m)]
    return np.array([L[j]+M[i] for i,j in V])
def hornrows():
    rows=[]
    for r in range(1,8):
        sh={tuple(s[i]-i for i in reversed(range(r))):s for s in it.combinations(range(8),r)}
        for l,B in sh.items():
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
                        h[list(B)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=hornrows(); assert len(H)==8499
G=np.column_stack([boundary(e,0).ravel() for e in np.eye(14,dtype=np.int64)])
bt=boundary(np.zeros(14,dtype=np.int64),1).ravel()
HC=H@G; ht=H@bt
assert HC.min()>=0 and set(ht)=={-1,0,1}
def minimal(v):
    seen=[]
    for r in sorted(set(map(tuple,v)),key=lambda r:(sum(r),r)):
        a=np.array(r)
        if not any(np.all(x<=a) for x in seen): seen.append(a)
    return np.array(seen,dtype=np.int64).reshape(-1,14)
endrows=np.zeros((2,14),dtype=np.int64)
endrows[0,[0,7]]=1; endrows[1,[6,13]]=1
neg=minimal(HC[ht==-1]); zrows=minimal(HC[ht==0]>0)
# For a residual with t-t' >=0 the only nonautomatic constraints,
# besides nonnegative input gaps, are p.g >= t-t' for these p.
R=minimal(np.vstack((neg,endrows)))
print("minimal rows: strict zero-slope, strict negative-slope, residual negative-slope",
      len(zrows),len(neg),len(R),flush=True)

# Explicit four-hive seeds of defect one. No completeness assumption on
# this catalogue is used in the exclusion.
Z=[]
for m in range(64):
    miss=[0,1]
    for j in range(2,8): miss.append(j if m>>(j-2)&1 else miss[-1])
    Z.append([int(1<=j<=7 and i>=miss[j]) for i,j in V])
Z=np.array(Z,dtype=np.int64)
req=Z@D.T
gs=((np.arange(1<<14)[:,None]>>np.arange(14))&1).astype(np.int16)
cap=gs@np.array([D@cart(e) for e in np.eye(14,dtype=np.int64)],dtype=np.int16)
ok=np.zeros((len(gs),64),dtype=bool)
for j,r in enumerate(req): ok[:,j]=np.all(cap>=r,axis=1)
count=ok.sum(axis=1)
seeds=[]; seedcert=[]
for k in np.flatnonzero(count>=4):
    if any(count[k^(1<<j)]>=4 for j in np.flatnonzero(gs[k])): continue
    g=gs[k].astype(np.int64)
    F=np.flatnonzero(ok[k])[:4]
    hs=cart(g)-Z[F]
    assert np.min(hs@D.T)>=0 and len(set(map(tuple,hs[:,ii])))==4
    bs=set(range(45))-set(ii)
    assert all(len(set(hs[:,r]))==1 for r in bs)
    B=boundary(g,1)
    for side,offset in [([ix[0,j] for j in range(9)],0),([ix[j,8] for j in range(9)],1),
                        ([ix[j,j] for j in range(9)],2)]:
        assert np.array_equal(np.diff(hs[0,side]),B[offset])
    seeds.append((g,1))
    seedcert.append(dict(g=g.tolist(),t=1,deficits=F.tolist()))
print("minimal binary four-hive seeds",len(seeds),
      "by number of positive input gaps",sorted(Counter(int(g.sum()) for g,t in seeds).items()),flush=True)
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
        self.add(f"(set-option :timeout {ms})")
    def ev(self,cmd):
        s=ze(self.ctx,cmd.encode()).decode().strip()
        assert "(error" not in s,s[:400]
        return s
    def add(self,cmd):
        if cmd:
            assert not self.ev(cmd)
            self.log.append(cmd)
    def vals(self,ns):
        s=self.ev("(get-value ("+" ".join(ns)+"))")
        pairs=re.findall(r"\((\w+)\s+(-?\d+|\(-\s+\d+\))\)",s)
        assert [x for x,y in pairs]==ns
        return np.array([int(y if "(" not in y else "-"+y.split()[1][:-1]) for x,y in pairs],dtype=np.int64)
    def close(self): zx(self.ctx)
def op(o,terms,empty):
    xs=list(terms)
    return empty if not xs else xs[0] if len(xs)==1 else "("+o+" "+" ".join(xs)+")"
def add(xs): return op("+",xs,"0")
def num(k): return str(int(k)) if k>=0 else f"(- {-int(k)})"
def lin(r,n):
    return add(x if k==1 else f"(* {num(k)} {x})" for k,x in zip(r,n) if k)
def ass(s): return "(assert "+s+")"
def decl(x): return f"(declare-const {x} Int)"
def define(x,s): return f"(define-fun {x} () Int {s})"
def ge(x,b): return f"(>= {x} {num(b)})"
names=[f"x{i}" for i in range(14)]
q=SMT(8000)
q.add("\n".join([decl(x) for x in names+["t"]]+[ass(ge(x,0)) for x in names]+[ass(ge("t",1))]))
q.add("\n".join(ass(ge(lin(r,names),1)) for r in zrows))
q.add("\n".join(ass(ge(f"(- {lin(r,names)} t)",1)) for r in neg))
q.add("\n".join(ass(ge(f"(- {lin(r,names)} t)",0)) for r in endrows))
resnames=[f"r{i}" for i in range(len(R))]
q.add("\n".join(define(n,f"(- {lin(r,names)} t)") for n,r in zip(resnames,R)))
# Lower bounds on R.g-t already asserted even when a Horn row is
# also an endpoint row. Use these only to omit tautological tests.
baseline=np.array([max([0]+[1 for z in neg if np.all(z<=r)]) for r in R])
ng=[add((names[i],names[7+i])) for i in range(7)]
for j in (0,6): ng[j]=f"(- {ng[j]} t)"
cg=[]
for z,gap in enumerate((names[:7],names[7:],ng)):
    for i,g in enumerate(gap):
        q.add(define(f"d{z}_{i}",g))
    c=add("(ite "+op("and",(f"(= d{z}_{k} 0)" for k in range(i,j+1)),"true")+" 1 0)"
          for i in range(7) for j in range(i,7))
    n=f"c{z}"; q.add(define(n,c)); q.add(ass(f"(<= {n} 9)")); cg.append(n)
q.add(define("cost",add(cg)))
q.add(ass("(<= cost 13)"))

def terms(g,t):
    out=[ge(n,b) for n,b in zip(names,g) if b]
    if t>1: out.append(ge("t",t))
    for n,b,lb in zip(resnames,R@g-t,baseline):
        if b>lb: out.append(ge(n,b))
    return out
def block(g,t): return ass("(not "+op("and",terms(g,t),"true")+")")
q.add("\n".join(block(g,t) for g,t in seeds))
print("seed dominance clauses: literal counts",sorted(Counter(len(terms(g,t)) for g,t in seeds).items()),
      "setup seconds",round(time.monotonic()-start,1),flush=True)

def fiber(g,t):
    B=boundary(g,t); l,m,n=B
    L=np.r_[0,np.cumsum(l)]; M=np.r_[0,np.cumsum(m)]; N=np.r_[0,np.cumsum(n)]
    base=np.array([L[j] if i==0 else L[8]+M[i] if j==8 else N[j] if i==j else 0 for i,j in V])
    s0=D@base
    z=[f"y{i}" for i in range(21)]
    sm=SMT(7000)
    sm.add("\n".join([decl(x) for x in z]+[ass(ge(lin(r,z),-b)) for r,b in zip(A,s0)]))
    out=[]; st=""
    for _ in range(4):
        st=sm.ev("(check-sat)")
        if st!="sat": break
        v=sm.vals(z); h=base.copy(); h[ii]=v
        assert min(D@h)>=0 and all(np.any(h!=j) for j in out)
        out.append(h)
        sm.add(ass(op("or",(f"(distinct {x} {num(k)})" for x,k in zip(z,v)),"false")))
    replay="\n".join(sm.log)+"\n(check-sat)\n"
    sm.close()
    return out,st,replay

outcomes={}; claims=[]; survivor=None
for label,restriction in [("cost13","(= cost 13)"),("lower","(<= cost 12)")]:
    deadline=start+(125 if label=="cost13" else 230)
    nround=0; reason="time budget"
    while time.monotonic()<deadline:
        q.add("(push)\n"+ass(restriction))
        st=q.ev("(check-sat)")
        if st!="sat":
            if st=="unsat":
                script="\n".join(q.log)+"\n(check-sat)\n"
                (work/(label+".smt2")).write_text(script)
                claims.append((label,script))
            q.add("(pop)")
            reason=st
            break
        val=q.vals(names+["t","cost"])
        q.add("(pop)")
        g=val[:14]; t,cost=map(int,val[14:])
        B=boundary(g,t)
        assert min(H@B.ravel())>=1 and np.all(np.diff(B,axis=1)<=0)
        assert not any(t>=u and min(g-a)>=0 and min(R@(g-a))>=t-u for a,u in seeds)
        hs,st,replay=fiber(g,t)
        if len(hs)!=4:
            survivor=dict(g=g.tolist(),t=t,B=B.tolist(),h=[z.tolist() for z in hs],status=st)
            (work/"fixed-fiber.smt2").write_text(replay)
            print("survivor, tangent certificate needed if exactly three",survivor,flush=True)
            reason="survivor"; break
        # Keeping the four interior deficits fixed, decrease input gaps as
        # far as these particular witnesses allow. This stays integral.
        Cmat=np.array([D@cart(e) for e in np.eye(14,dtype=np.int64)]).T
        assert Cmat.min()>=0
        S=hs@D.T
        a=g.copy()
        for k,r in enumerate(Cmat.T):
            inds=r>0
            dec=min(int(a[k]),int(np.min(S[:,inds]//r[inds])) if np.any(inds) else int(a[k]))
            a[k]-=dec; S-=dec*r
        hs=hs-cart(g)+cart(a)
        assert np.array_equal(hs@D.T,S) and np.min(S)>=0
        seeds.append((a,t)); seedcert.append(dict(g=a.tolist(),t=t,hives=hs.tolist()))
        q.add(block(a,t)); nround+=1
        if nround<=2: print("new reusable seed",label,"cost at discovery",cost,"t",t,"gaps",a.tolist(),flush=True)
    outcomes[label]=[reason,nround]
    print(label,reason,"additional seeds",nround,"elapsed",round(time.monotonic()-start,2),flush=True)
    if survivor: break

# Retain a proof-producing replay, not an empty proof file inferred
# from an UNSAT return code. Distinguish replay from independent checking.
import hashlib
for label,script in claims:
    if time.monotonic()>start+247: break
    sm=SMT(13000,proof=True)
    body=script.rsplit("(check-sat)",1)[0].replace("(set-option :timeout 8000)","")
    sm.add(body)
    ans=sm.ev("(check-sat)")
    if ans=="unsat":
        proof=sm.ev("(get-proof)").encode()
        assert len(proof)>20
        (work/(label+".z3proof")).write_bytes(proof)
        print(label,"proof-producing replay: bytes",len(proof),"sha256",hashlib.sha256(proof).hexdigest(),flush=True)
    else: print(label,"proof-producing replay",ans,flush=True)
    sm.close()
(work/"audit.json").write_text(json.dumps(dict(V=V,D=D.tolist(),R=R.tolist(),negative=neg.tolist(),
    zero=zrows.tolist(),seeds=seedcert,outcomes=outcomes,survivor=survivor),separators=(",",":")))
q.close()
print("unbounded highest-root slice outcomes",outcomes,"retained four-hive certificates",len(seedcert),flush=True)
```
