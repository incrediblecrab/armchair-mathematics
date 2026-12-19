```python
import ctypes as C, ctypes.util, hashlib, itertools as it, json, pathlib, re, tempfile, time
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8paired_",dir=".")).resolve()
print("audit directory",work,flush=True)

# Test the last two margin holes at EVERY positive Horn margin, not just
# margin >=11. Then reuse the four-hive certificates on other masks with
# the same two paired factors. There is no bound on partition sizes.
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
def hornrows():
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
H=hornrows(); assert len(H)==8499
col=np.array([[int(i<=j) for i in range(8)] for j in range(7)])
rank=H[:,:8].sum(axis=1)
Q=np.column_stack([8*(H[:,i:i+8]@z)-sgn*int(z.sum())*rank
                   for i,sgn,cols in [(0,1,col),(8,1,col),(16,-1,col[::-1])]
                   for z in cols])
def boundary(g):
    a,b,c=g.reshape(3,7)
    l=a@col; m=b@col; n=c[::-1]@col
    off,rem=divmod(int(l.sum()+m.sum()-n.sum()),8)
    assert rem==0 and off>=0
    return tuple(tuple(map(int,z)) for z in (l,m,n+off))
def rat(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    den=lcm(*(q.denominator for q in f))
    return np.array([int(q*den) for q in f],dtype=object),den

def reduce_rows(G):
    # All deleted inequalities are certified, first by coordinate
    # dominance, then by exact nonnegative linear combinations.
    u=np.unique(G//np.gcd.reduce(abs(G),axis=1)[:,None],axis=0)
    k=G.shape[1]; ident=np.eye(k,dtype=int)
    pool=[]; deaths=[]
    for r in u[np.argsort(u.sum(axis=1),kind="stable")]:
        if min(r)>=0: continue
        if any(np.all(x<=r) for x in pool): continue
        pool.append(r)
    pool=list(ident)+pool
    for j in reversed(range(k,len(pool))):
        r=pool[j]; rest=np.array(pool[:j]+pool[j+1:])
        lp=linprog(np.zeros(len(rest)),A_eq=rest.T,b_eq=r,bounds=(0,None),method="highs")
        if not lp.success: continue
        nz=np.flatnonzero(lp.x>1e-10)
        y,den=rat(lp.x[nz])
        if min(y)<0 or not np.array_equal(y@rest[nz],den*r): continue
        deaths.append([r.tolist(),den,[[int(c),z.tolist()] for c,z in zip(y,rest[nz])]])
        del pool[j]
    return np.array(pool),deaths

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
    def val(self,ns):
        s=self.ev("(get-value ("+" ".join(ns)+"))")
        pairs=re.findall(r"\((\w+)\s+(-?\d+|\(-\s+\d+\))\)",s)
        assert [x for x,y in pairs]==ns
        return np.array([int(y if "(" not in y else "-"+y.split()[1][:-1]) for x,y in pairs])
    def close(self): zx(self.ctx)
def num(k): return str(int(k)) if k>=0 else f"(- {-int(k)})"
def lin(r,n):
    t=[x if k==1 else f"(* {num(k)} {x})" for k,x in zip(r,n) if k]
    return "0" if not t else t[0] if len(t)==1 else "(+ "+" ".join(t)+")"
def decl(x): return f"(declare-const {x} Int)"
def ass(x): return "(assert "+x+")"
def different(ns,vs):
    return ass("(or "+" ".join(f"(distinct {n} {num(k)})" for n,k in zip(ns,vs))+")")
def fixed(B):
    base=np.zeros(45,dtype=int)
    for k,(b,side) in enumerate(zip(B,sides)):
        base[side]=np.r_[0,np.cumsum(b)]+(sum(B[0]) if k==1 else 0)
    z=[f"y{i}" for i in range(21)]
    sm=SMT(3000)
    sm.put("\n".join([decl(x) for x in z]+[ass(f"(>= {lin(r,z)} {num(-b)})") for r,b in zip(A,D@base)]))
    hs=[]; st=""
    for _ in range(4):
        st=sm.ev("(check-sat)")
        if st!="sat": break
        v=sm.val(z); h=base.copy(); h[ii]=v
        assert min(D@h)>=0 and all(np.any(h!=j) for j in hs)
        for side,b in zip(sides,B): assert np.array_equal(np.diff(h[side]),b)
        hs.append(h); sm.put(different(z,v))
    script="\n".join(sm.log)+"\n(check-sat)\n"; sm.close()
    return hs,st,script
def tangent(h):
    Z=np.flatnonzero(D@h==0); G=A[Z]; k=len(G)
    if not k: return [21,21,[],[0]*21,[]]
    lp=linprog(np.r_[np.zeros(21),-np.ones(k)],A_ub=np.c_[-G,np.eye(k)],b_ub=np.zeros(k),
               bounds=[(None,None)]*21+[(0,1)]*k,method="highs")
    assert lp.success
    x,_=rat(lp.x[:21]); y,_=rat(-lp.ineqlin.marginals); gx=G@x
    assert min(gx)>=0 and min(y)>=0 and not any(y@G) and all((gx==0)==(y>0))
    return [21-Matrix(G[gx==0]).rank(),21-Matrix(G).rank(),Z.tolist(),x.tolist(),y.tolist()]

# Search for a small boundary below each surviving model. Boundaries
# need not lie in the relative interior to be valid four-hive seeds.
# Test small feasible summands by subtracting them from the model. The
# final seed still has four explicitly checked hives; minimality is not
# needed for either of the implications.
def lattice_step(w,r):
    state={(0,0)}
    for a,b in zip(w,r):
        state={((x+k*int(a))%8,(y+k*int(b))%8) for x,y in state for k in range(8)}
    return gcd(8,*(y for x,y in state if x==0))

def rev(m): return int(f"{m:07b}"[::-1],2)
def cost(m): return sum(1 for i in range(7) for j in range(i,7) if not m&(((1<<(j-i+1))-1)<<i))
def orbit(p): return {a for w in [p,tuple(map(rev,p))] for a in it.permutations(w)}
bank={}; outcomes={}; survivor=None; proofs=[]
patterns=[26,41]+sorted([m for m in range(128) if cost(m)<=5 and m<=rev(m) and m not in (26,41)],
                          key=lambda m:(-cost(m),m))
for turn,m in enumerate(patterns):
    if time.monotonic()>start+236: break
    p=(m,42,42); tag=str(m); t0=time.monotonic()
    inds=np.array([7*k+j for k,b in enumerate(p) for j in range(7) if b>>j&1])
    active=set(map(int,inds)); w=inds%7+1; G=Q[:,inds]
    if np.any(np.all(G==0,axis=1)):
        z=int(np.flatnonzero(np.all(G==0,axis=1))[0])
        outcomes[tag]=["forced Horn equality",z]
        print("mask",p,"identically zero proper Horn row",z,flush=True)
        continue
    E,deaths=reduce_rows(G)
    low=np.array([lattice_step(w,r) for r in E])
    q=SMT(4000); X=[f"x{i}" for i in inds]; rn=[f"r{i}" for i in range(len(E))]
    q.put("\n".join([decl(x) for x in X]+[ass(f"(= (mod {lin(w,X)} 8) 0)")]+
          [f"(define-fun {n} () Int {lin(r,X)})\n"+ass(f"(>= {n} {b})") for n,r,b in zip(rn,E,low)]))
    installed=[]
    def install(g):
        f=E@g[inds]
        assert min(f)>=0
        terms=[f"(< {n} {int(v)})" for n,v,b in zip(rn,f,low) if v>b]
        q.put(ass("(or "+" ".join(terms)+")" if terms else "false"))
        installed.append(tuple(map(int,g)))
    for g0 in bank:
        g=np.array(g0)
        if all(int(k) in active for k in np.flatnonzero(g)): install(g)
    k=len(inds)
    # Candidate removable summands (not an assumption on the unknown boundary).
    arr=((np.arange(2**k)[:,None]>>np.arange(k))&1).astype(np.int64)
    arr=arr[((arr@w)%8==0)&arr.any(axis=1)]
    arr=arr[(arr@E.T).min(axis=1)>=0]
    arr=arr[np.argsort(-arr.sum(axis=1),kind="stable")]
    F=arr@E.T
    end=min(start+240,t0+(62 if turn<2 else 11))
    rounds=0; reason="budget"; script=None
    while time.monotonic()<end:
        st=q.ev("(check-sat)")
        if st!="sat":
            reason=st; script="\n".join(q.log)+"\n(check-sat)\n"
            break
        val=q.val(X); g=np.zeros(21,dtype=int); g[inds]=val
        B=boundary(g)
        assert np.array_equal(Q@g,8*(H@np.array(B).ravel())) and min(Q@g)>=8
        hs,st,fixedscript=fixed(B)
        if len(hs)!=4:
            survivor=dict(g=g.tolist(),B=B,h=[h.tolist() for h in hs],status=st,
                          tangents=[tangent(h) for h in hs] if len(hs)==3 and st=="unsat" else [])
            (work/"fixed-fiber.smt2").write_text(fixedscript)
            reason="survivor"; print("survivor",survivor,flush=True); break
        val0=val.copy(); attempts=0
        for j in np.flatnonzero(np.all(F<=E@val,axis=1)):
            if attempts>=20 or time.monotonic()>end: break
            v=val-arr[j]
            if min(E@v)<0: continue
            g1=g.copy(); g1[inds]=v
            if (Q@g1).min()<0: raise ArithmeticError("invalid row reduction")
            cand,_,_=fixed(boundary(g1)); attempts+=1
            if len(cand)==4: hs=cand; val=v
        g[inds]=val
        assert np.min(Q@g)>=0 and (Q[:,inds]@(val0-val)).min()>=0 and min(val0-val)>=0
        key=tuple(map(int,g))
        assert key not in bank
        bank[key]=dict(B=boundary(g),interiors=[h[ii].tolist() for h in hs])
        install(g); rounds+=1
    q.close()
    if script is not None:
        (work/(tag+".smt2")).write_text(script)
    outcomes[tag]=[reason,rounds,len(installed)]
    (work/(tag+"-audit.json")).write_text(json.dumps(dict(mask=p,forms=E.tolist(),
        lattice_steps=low.tolist(),reductions=deaths,seeds=installed,outcome=outcomes[tag]),separators=(",",":")))
    print("tensor masks",p,"cost",cost(m)+8,"cone forms",len(E),"outcome",outcomes[tag],
          "seconds",round(time.monotonic()-t0,2),flush=True)
    if turn<2 and reason=="unsat":
        sm=SMT(11000,True); sm.put(script.rsplit("(check-sat)",1)[0].replace("(set-option :timeout 4000)",""))
        ans=sm.ev("(check-sat)")
        if ans=="unsat":
            blob=sm.ev("(get-proof)").encode()
            assert len(blob)>20
            (work/(tag+".z3proof")).write_bytes(blob)
            proofs.append([tag,len(blob),hashlib.sha256(blob).hexdigest()])
        sm.close()
    if survivor: break

solved={p for m,v in outcomes.items() if v[0] in ("unsat","forced Horn equality") for p in orbit((int(m),42,42))}
print("all-margin exclusions, ordered tensor masks by total cost",
      sorted(Counter(sum(map(cost,p)) for p in solved).items()),"four-hive seeds",len(bank),
      "proof-producing replays",proofs,"elapsed",round(time.monotonic()-start,1),flush=True)
(work/"bank.json").write_text(json.dumps([[list(g),v] for g,v in bank.items()],separators=(",",":")))
(work/"summary.json").write_text(json.dumps(dict(outcomes=outcomes,proofs=proofs,survivor=survivor)))
```
