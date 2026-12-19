```python
import ctypes as C, ctypes.util, itertools as it, json, pathlib, re, tempfile, threading, time
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
from pysat.solvers import Solver
from pysat.formula import CNF

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8global_",dir=".")).resolve()
print("audit directory",work,flush=True)
V=[(i,j) for j in range(9) for i in range(j+1)]
ix={p:k for k,p in enumerate(V)}
I=[p for p in V if 0<p[0]<p[1]<8]
D=[]; edges=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            v=[0]*45
            for p,k in zip(P,(1,1,-1,-1)): v[ix[p]]=k
            D.append(v); edges.append(P[:2])
D=np.array(D,dtype=np.int64); A=D[:,[ix[p] for p in I]].copy()
assert A.shape==(84,21)
side=[[ix[0,i] for i in range(9)],[ix[i,8] for i in range(9)],[ix[i,i] for i in range(9)]]
P=np.concatenate([np.diff(np.eye(45,dtype=np.int64)[v],axis=0) for v in side])
pairs={(D[a]+D[b]).tobytes():(a,b) for a,b in it.combinations(range(84),2)}
walls=[[pairs[(P[k+i]-P[k+i+1]).tobytes()] for i in range(7)] for k in (0,8,16)]
def rat(x):
    v=[Fraction(float(z)).limit_denominator(100000) for z in x]
    d=lcm(*(q.denominator for q in v))
    return np.array([int(q*d) for q in v],dtype=np.int64),d
def rank(g):
    return DomainMatrix.from_list(g.tolist(),ZZ).rank() if len(g) else 0

def horns():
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
                for m,count in cnt.items():
                    if count==1:
                        h=np.zeros(24,dtype=np.int64)
                        h[list(B)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=horns()
assert len(H)==8499
sat=Solver(name="g4"); cnf=[]; top=84
def fresh():
    global top
    top+=1
    return top
def clause(c):
    c=list(map(int,c)); cnf.append(c); sat.add_clause(c)
for p in I:
    seen={}
    for a,b in it.combinations([r for r,e in enumerate(edges) if p in e],2):
        key=(D[a]+D[b]).tobytes()
        if key in seen:
            c,d=seen[key]
            for k in (a,b): clause([-k-1,c+1,d+1])
            for k in (c,d): clause([-k-1,a+1,b+1])
        else: seen[key]=(a,b)
with (work/"horn.jsonl").open("x") as f:
    for row in H:
        w=row@P
        lp=linprog(np.zeros(84),A_eq=D.T,b_eq=w,bounds=(0,None),method="highs")
        assert lp.success
        y,d=rat(lp.x)
        assert np.all(y>=0) and np.array_equal(y@D,d*w)
        nz=np.flatnonzero(y); clause(nz+1)
        print(json.dumps([row.tolist(),d,[(int(k),int(y[k])) for k in nz]]),file=f)

# Equality of any two parts is equivalent to all intervening wall slacks
# being zero. Count these pairs, not just adjacent equalities.
T=fresh(); clause([T])
adj=[]; flags=[]
for wall in walls:
    E=[]; single=[]
    for i in range(7):
        need=set()
        for j in range(i,7):
            need.update(r+1 for r in wall[j])
            e=fresh(); E.append(e)
            for k in sorted(need): clause([-e,-k])
            clause([e,*sorted(need)])
            if i==j: single.append(e)
    adj.append(single)
    prev=[T]+[-T]*10
    for e in E:
        cur=[T]
        for j in range(1,11):
            a,b,o=prev[j],prev[j-1],fresh()
            clause([-a,o]); clause([-b,-e,o]); clause([-o,a,b]); clause([-o,a,e])
            cur.append(o)
        prev=cur
    clause([-prev[10]])
    F=[]
    for j in range(10):
        f=fresh(); F.append(f)
        clause([-f,prev[j]]); clause([-f,-prev[j+1]]); clause([f,-prev[j],prev[j+1]])
    flags.append(F)
sel13,selLow=fresh(),fresh()
for a,b in it.product(range(10),repeat=2):
    key=[-flags[0][a],-flags[1][b]]
    c=13-a-b
    clause([-sel13,*key]+([flags[2][c]] if 0<=c<=9 else []))
    clause([-selLow,*key]+flags[2][:max(0,min(10,c))])

def halves(M):
    q=np.zeros((1,84),dtype=np.int8)
    for v in M.T: q=np.concatenate((q,q+v))
    return q
L,R=halves(A[:,:11].astype(np.int8)),halves(A[:,11:].astype(np.int8))
codes=[]; lows=[]; highs=[]; weights=[]
for j in range(0,len(R),4):
    q=(R[j:j+4,None,:]+L[None,:,:]).reshape(-1,84)
    for sign in (1,-1):
        a=q if sign==1 else -q
        idx=np.flatnonzero(a.min(axis=1)>=-1); nums=j*len(L)+idx
        nz=nums!=0; idx,nums=idx[nz],nums[nz]
        neg=a[idx]<0; pack=np.zeros((len(nums),16),dtype=np.uint8)
        pack[:,:11]=np.packbits(neg,axis=1,bitorder="little")
        words=pack.view("<u8")
        codes.append((sign*nums).astype(np.int32))
        lows.append(words[:,0].copy()); highs.append(words[:,1].copy())
        weights.append(neg.sum(axis=1,dtype=np.uint8))
codes,lows,highs,weights=map(np.concatenate,(codes,lows,highs,weights))
perm=np.argsort(weights,kind="stable")
codes,lows,highs=codes[perm],lows[perm],highs[perm]
def cat(supp):
    mask=sum(1<<int(i) for i in np.flatnonzero(supp))
    l=np.uint64(mask&((1<<64)-1)); h=np.uint64(mask>>64)
    found=np.flatnonzero(((lows & ~l)==0)&((highs & ~h)==0))[:12]
    return [np.array([((abs(int(c))>>i)&1)*(1 if c>0 else -1) for i in range(21)]) for c in codes[found]]
trans=[]
for perm3 in it.permutations(range(3)):
    v=[]
    for i,j in I:
        b=[i,j-i,8-j]; a,c,_=(b[k] for k in perm3)
        v.append(I.index((a,a+c)))
    trans.append(v)
moves={}; cert=[]; one=two=None
def learn(v):
    global one,two
    for perm3 in trans:
        w=v[perm3]; key=tuple(map(int,w))
        if key in moves: continue
        t=np.maximum(0,-A@w)
        assert np.any(w) and max(t)<=1
        need=np.flatnonzero(t)
        f,b,c=fresh(),fresh(),fresh()
        clause([f]+[-k-1 for k in need]); clause([-f,b])
        if one is not None: clause([-one,b]); clause([-one,-f,c])
        if two is not None: clause([-two,c]); clause([-two,-f])
        one,two=b,c; moves[key]=f
        cert.append([list(key),need.tolist()])
for e in np.eye(21,dtype=np.int64):
    learn(e); learn(-e)

def learn3(vs):
    assert len({tuple(v) for v in vs})>=3
    for v in vs: learn(v)
    # A direct dominance clause accelerates propagation; it is redundant
    # with the incremental counter, and is independently checkable.
    for pp in trans:
        U=np.array([v[pp] for v in vs[:3]])
        t=np.maximum(0,-np.min(U@A.T,axis=0))
        assert max(t)<=1
        clause([-r-1 for r in np.flatnonzero(t)])

lib=C.CDLL(ctypes.util.find_library("z3")); ptr=C.c_void_p
def fn(n,r,*a):
    f=getattr(lib,"Z3_"+n); f.restype=r; f.argtypes=list(a); return f
zc=fn("mk_config",ptr); zm=fn("mk_context",ptr,ptr); zd=fn("del_config",None,ptr)
zx=fn("del_context",None,ptr); ze=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def getmoves(S):
    cfg=zc(); ctx=zm(cfg); zd(cfg)
    def ev(cmd):
        a=ze(ctx,cmd.encode()).decode().strip()
        assert "error" not in a,a
        return a
    ns=[f"x{i}" for i in range(21)]
    sm=lambda xs:"(+ 0 "+" ".join(xs)+")" if xs else "0"
    num=lambda k:str(int(k)) if k>=0 else f"(- {-int(k)})"
    cmds=["(set-option :timeout 1800)"]+[f"(declare-const {n} Int)" for n in ns]
    for b,a in zip(S,A):
        left=sm([num(b)]+[n for n,k in zip(ns,a) if k==1]); right=sm([n for n,k in zip(ns,a) if k==-1])
        cmds.append(f"(assert (>= {left} {right}))")
    def exc(v): return "(assert (or "+" ".join(f"(distinct {n} {num(k)})" for n,k in zip(ns,v))+"))"
    cmds.append(exc([0]*21)); ev("\n".join(cmds)); out=[]; st=""
    for _ in range(3):
        st=ev("(check-sat)")
        if st!="sat": break
        val=ev("(get-value ("+" ".join(ns)+"))")
        pairs=re.findall(r"\((x\d+)\s+(-?\d+|\(-\s+\d+\))\)",val)
        assert [x for x,y in pairs]==ns
        v=np.array([int(y if "(" not in y else "-"+y.split()[1][:-1]) for x,y in pairs])
        assert min(S+A@v)>=0 and np.any(v) and all(np.any(w!=v) for w in out)
        out.append(v); cmds.append(exc(v)); ev(cmds[-1])
    zx(ctx)
    return out,st,"\n".join(cmds)+"\n(check-sat)\n"

extras=[]; stats=Counter(); obstructions=[]
def process(supp):
    vs=cat(supp)
    if len(vs)>=3:
        learn3(vs); stats["catalogue"]+=1
        return True
    pos=np.flatnonzero(supp); zero=np.flatnonzero(1-supp)
    lp=linprog(np.zeros(45),A_eq=D[zero],b_eq=np.zeros(len(zero)),A_ub=-D[pos],
               b_ub=-np.ones(len(pos)),bounds=(None,None),method="highs")
    if lp.status==2:
        dual=linprog(np.zeros(84),A_eq=np.vstack((D.T,supp)),b_eq=[0]*45+[1],
                     bounds=[(0,None) if t else (None,None) for t in supp],method="highs")
        assert dual.success
        y,d=rat(dual.x)
        assert not np.any(y@D) and min(y[pos])>=0 and y@supp==d
        neg=np.flatnonzero(y<0); plus=np.flatnonzero(y>0)
        for k in plus: clause([-k-1]+(neg+1).tolist())
        for k in neg: clause([-k-1]+(plus+1).tolist())
        extras.append(["balance",y.tolist()]); stats["balance"]+=1
        return True
    assert lp.success
    hh,d=rat(lp.x); S=D@hh
    assert min(S[pos])>=d and np.all(S[zero]==0) and min(H@(P@hh))>=1
    G=A[zero]; k=len(G)
    tan=linprog(np.r_[np.zeros(21),-np.ones(k)],A_ub=np.c_[-G,np.eye(k)],b_ub=np.zeros(k),
                bounds=[(None,None)]*21+[(0,1)]*k,method="highs")
    assert tan.success
    x,_=rat(tan.x[:21]); y,_=rat(-tan.ineqlin.marginals); gx=G@x
    assert np.all(gx>=0) and np.all(y>=0) and not np.any(y@G) and np.all((gx==0)==(y>0))
    dim,lin=21-rank(G[gx==0]),21-rank(G)
    if dim<=2 and lin<=1:
        clause(zero+1); extras.append(["cone",zero.tolist(),x.tolist(),y.tolist(),dim,lin])
        stats["cone"]+=1
        return True
    vs,st,_=getmoves(supp)
    if len(vs)==3:
        learn3(vs); stats["mixed"]+=1
        return True
    lb=supp.copy(); witnesses=[]
    for j in pos:
        q=linprog(D[j],A_eq=D[zero],b_eq=np.zeros(k),A_ub=-D[pos],b_ub=-np.ones(len(pos)),
                  bounds=(None,None),method="highs")
        assert q.success
        coeff,den=rat(np.r_[q.eqlin.marginals,-q.ineqlin.marginals])
        w=np.zeros(84,dtype=np.int64); w[zero]=coeff[:k]; w[pos]=coeff[k:]
        assert min(w[pos])>=0 and np.array_equal(w@D,den*D[j])
        b=(int(w[pos].sum())+den-1)//den
        if b>1: lb[j]=b; witnesses.append([int(j),b,den,w.tolist()])
    vs,st,_=getmoves(lb)
    if len(vs)==3:
        clause([-(i+1) if b else i+1 for i,b in enumerate(supp)])
        extras.append(["implied",supp.tolist(),witnesses,[v.tolist() for v in vs]])
        stats["implied"]+=1
        return True
    actual,ast,replay=getmoves(S)
    item=dict(h=hh.tolist(),boundary=(P@hh).reshape(3,8).tolist(),span=dim,lineality=lin,
              actual_status=ast,actual_moves=[v.tolist() for v in actual],lb=lb.tolist(),lb_status=st)
    obstructions.append(item)
    if len(actual)==2 and ast=="unsat":
        (work/"candidate.smt2").write_text(replay); print("CANDIDATE",item,flush=True)
    stats["not resolved by support"]+=1
    return False

def run(name,assumptions,seconds):
    deadline=min(start+236,time.monotonic()+seconds)
    counts=stats.copy(); reason="time budget"
    while time.monotonic()<deadline:
        sat.conf_budget(18000)
        ans=sat.solve_limited(assumptions=assumptions)
        if ans is None: continue
        if ans is False:
            reason="UNSAT"
            break
        model=set(sat.get_model())
        supp=np.array([int(i+1 in model) for i in range(84)])
        if not process(supp):
            reason="unresolved support"
            break
    print(name,reason,"new rounds",dict(stats-counts),"total moves",len(moves),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if reason=="UNSAT":
        path=work/(name+".cnf")
        problem=cnf+[[a] for a in assumptions]
        CNF(from_clauses=problem).to_file(str(path))
        with Solver(name="g4",bootstrap_with=problem,with_proof=True) as pf:
            timer=threading.Timer(min(12,max(1,start+253-time.monotonic())),pf.interrupt)
            timer.start()
            try: answer=pf.solve_limited(expect_interrupt=True)
            finally: timer.cancel()
            if answer is False:
                proof=pf.get_proof(); (work/(name+".drat")).write_text("\n".join(proof)+"\n")
                print(name,"standalone proof lines",len(proof),flush=True)
    return reason

print("setup seconds",round(time.monotonic()-start,2),"catalogue",len(codes),flush=True)
mask69=[-v if (69>>i)&1 else v for i,v in enumerate(adj[0])]
outcomes={}
for name,ass,secs in [
    ("cost13_lambda69",[sel13,*mask69],30),
    ("cost13_all",[sel13],108),
    ("cost0_to_12_all",[selLow],76)]:
    outcomes[name]=run(name,ass,secs)
    if (work/"candidate.smt2").is_file(): break
(work/"clauses.json").write_text(json.dumps(dict(V=V,D=D.tolist(),walls=walls,learned_moves=cert,
                         extras=extras,obstructions=obstructions,outcomes=outcomes),separators=(",",":")))
CNF(from_clauses=cnf).to_file(str(work/"base.cnf"))
print("outcomes",outcomes,"variables",top,"clauses",len(cnf),"obstructions",len(obstructions),flush=True)
if obstructions: print("first unresolved support",obstructions[0],flush=True)
sat.delete()
```
