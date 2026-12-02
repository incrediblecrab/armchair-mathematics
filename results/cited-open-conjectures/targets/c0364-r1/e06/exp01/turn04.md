```python
import ctypes as C, ctypes.util, itertools as it, json, pathlib, tempfile, time
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import CNF

start = time.monotonic()
work = pathlib.Path(tempfile.mkdtemp(prefix="hive8support_", dir=".")).resolve()
print("audit directory", work, flush=True)
V = [(i,j) for j in range(9) for i in range(j+1)]
ix = {p:k for k,p in enumerate(V)}
I = [p for p in V if 0<p[0]<p[1]<8]
ii = [ix[p] for p in I]
D, edges = [], []
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P = [(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            r = [0]*45
            for p,k in zip(P,(1,1,-1,-1)): r[ix[p]]=k
            D.append(r); edges.append(P[:2])
D = np.array(D,dtype=np.int64)
A = D[:,ii].copy()
assert A.shape==(84,21)
def exactvec(x):
    f = [Fraction(float(t)).limit_denominator(100000) for t in x]
    den = lcm(*(t.denominator for t in f))
    return np.array([int(t*den) for t in f],dtype=np.int64),den
def bm(indices):
    return sum(1<<int(i) for i in indices)
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m-=v

sides = [[ix[0,i] for i in range(9)], [ix[i,8] for i in range(9)],
         [ix[i,i] for i in range(9)]]
P = np.concatenate([np.diff(np.eye(45,dtype=np.int64)[side],axis=0) for side in sides])
# Each wall gap is the sum of two nonnegative rhombus slacks.
pair = {(D[a]+D[b]).tobytes():(a,b) for a,b in it.combinations(range(84),2)}
walls = [[pair[(P[k+i]-P[k+i+1]).tobytes()] for i in range(7)] for k in (0,8,16)]
dep = []
for p in I:
    bucket = {}
    for a,b in it.combinations([r for r,e in enumerate(edges) if p in e],2):
        k=(D[a]+D[b]).tobytes()
        if k in bucket:
            c,d=bucket[k]
            dep.extend([[-x-1,c+1,d+1] for x in (a,b)])
            dep.extend([[-x-1,a+1,b+1] for x in (c,d)])
        else: bucket[k]=(a,b)

def hornrows():
    rows=[]
    for r in range(1,8):
        sh={tuple(s[i]-i for i in reversed(range(r))):s
            for s in it.combinations(range(8),r)}
        for l,B in sh.items():
            for n,K in sh.items():
                if any(x>y for x,y in zip(l,n)): continue
                cells=[(i,j) for i in range(r) for j in range(n[i],l[i],-1)]
                g=[[0]*10 for _ in range(r)]; u=[0]*r; cnt=Counter()
                def visit(e):
                    if e==len(cells):
                        cnt[tuple(u)]+=1
                        return
                    i,j=cells[e]
                    for q in range(1+(g[i-1][j] if i else 0),min(i+1,g[i][j+1] or r)+1):
                        if u[q-1]>=8-r or (q>1 and u[q-2]<=u[q-1]): continue
                        g[i][j]=q; u[q-1]+=1
                        visit(e+1)
                        u[q-1]-=1; g[i][j]=0
                visit(0)
                for m,k in cnt.items():
                    if k==1:
                        h=np.zeros(24,dtype=np.int64)
                        h[list(B)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=hornrows()
assert len(H)==8499
# Positive-support Horn clauses, with exact Farkas certificates. Only
# necessary conditions are used, so even an incomplete list is sound.
hornclauses=[]; hf=[]
for idx,row in enumerate(H@P):
    lp=linprog(np.zeros(84),A_eq=D.T,b_eq=row,bounds=(0,None),method="highs")
    assert lp.success
    y,d=exactvec(lp.x)
    assert min(y)>=0 and np.array_equal(y@D,d*row)
    nz=np.flatnonzero(y)
    hornclauses.append((nz+1).tolist())
    hf.append([idx,d,[[int(i),int(y[i])] for i in nz]])
(work/"horn.json").write_text(json.dumps(hf,separators=(",",":")))
print("checked Horn certificates",len(hf),"local balance clauses",len(dep),
      "seconds",round(time.monotonic()-start,1),flush=True)

# Catalogue all +/- indicators of subsets of the 21 interiors whose
# feasibility can be guaranteed using only slack >=1. This catalogue
# is for discovery; every learned move is checked directly against A.
def halves(mat):
    x=np.zeros((1,84),dtype=np.int8)
    for col in mat.T: x=np.concatenate((x,x+col))
    return x
alt=A.astype(np.int8)
lo,hi=halves(alt[:,:11]),halves(alt[:,11:])
codes=[]; lows=[]; highs=[]; weights=[]
for j in range(0,len(hi),4):
    q=(hi[j:j+4,None,:]+lo[None,:,:]).reshape(-1,84)
    for sign in (1,-1):
        a=q if sign==1 else -q
        idxs=np.flatnonzero(a.min(axis=1)>=-1)
        nums=j*len(lo)+idxs
        ok=nums!=0; idxs,nums=idxs[ok],nums[ok]
        neg=a[idxs]<0
        packed=np.zeros((len(nums),16),dtype=np.uint8)
        packed[:,:11]=np.packbits(neg,axis=1,bitorder="little")
        words=packed.view("<u8")
        codes.append((sign*nums).astype(np.int32))
        lows.append(words[:,0].copy()); highs.append(words[:,1].copy())
        weights.append(neg.sum(axis=1,dtype=np.uint8))
codes,lows,highs,weights=map(np.concatenate,(codes,lows,highs,weights))
perm=np.argsort(weights,kind="stable")
codes,lows,highs=codes[perm],lows[perm],highs[perm]
def cat(support,limit=16):
    low=np.uint64(support&((1<<64)-1)); high=np.uint64(support>>64)
    found=np.flatnonzero(((lows & ~low)==0)&((highs & ~high)==0))[:limit]
    return [np.array([((abs(int(c))>>i)&1)*(1 if c>0 else -1) for i in range(21)])
            for c in codes[found]]
trans=[]
for perm3 in it.permutations(range(3)):
    v=[]
    for i,j in I:
        b=[i,j-i,8-j]
        a,c,_=(b[k] for k in perm3)
        v.append(I.index((a,a+c)))
    trans.append(v)
print("catalogue",len(codes),"unit-threshold displacements",flush=True)

# Exact fixed-slack integer queries, including mixed-sign displacements.
lib=C.CDLL(ctypes.util.find_library("z3")); ptr=C.c_void_p
def zfn(n,r,*a):
    f=getattr(lib,"Z3_"+n); f.restype=r; f.argtypes=list(a); return f
zc=zfn("mk_config",ptr); zm=zfn("mk_context",ptr,ptr)
zd=zfn("del_config",None,ptr); zx=zfn("del_context",None,ptr)
ze=zfn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def getmoves(slack):
    import re
    cfg=zc(); ctx=zm(cfg); zd(cfg)
    def ev(x):
        ans=ze(ctx,x.encode()).decode().strip()
        assert "error" not in ans,ans
        return ans
    ns=[f"x{i}" for i in range(21)]
    sm=lambda xs:"(+ 0 "+" ".join(xs)+")" if xs else "0"
    num=lambda k:str(int(k)) if k>=0 else f"(- {-int(k)})"
    cmds=["(set-option :timeout 2500)"]+[f"(declare-const {n} Int)" for n in ns]
    for b,a in zip(slack,A):
        left=sm([num(b)]+[n for n,k in zip(ns,a) if k==1])
        right=sm([n for n,k in zip(ns,a) if k==-1])
        cmds.append(f"(assert (>= {left} {right}))")
    def exc(v):
        return "(assert (or "+" ".join(f"(distinct {n} {num(k)})" for n,k in zip(ns,v))+"))"
    cmds.append(exc([0]*21))
    ev("\n".join(cmds)); out=[]; st=""
    for _ in range(3):
        st=ev("(check-sat)")
        if st!="sat": break
        val=ev("(get-value ("+" ".join(ns)+"))")
        pairs=re.findall(r"\((x\d+)\s+(-?\d+|\(-\s+\d+\))\)",val)
        assert [x for x,y in pairs]==ns
        v=np.array([int(y if "(" not in y else "-"+y.split()[1][:-1]) for x,y in pairs])
        assert min(slack+A@v)>=0 and np.any(v) and all(np.any(w!=v) for w in out)
        out.append(v); cmds.append(exc(v)); ev(cmds[-1])
    zx(ctx)
    return out,st,"\n".join(cmds)+"\n(check-sat)\n"

# An arbitrary anchor is represented by 84 booleans. If three distinct
# moves are feasible, it cannot be a counterexample. An incremental
# at-most-two counter combines moves found at unrelated anchors/costs.
sat=Solver(name="g4"); clauses=[]; top=84; one=two=None
def clause(c):
    c=list(map(int,c)); clauses.append(c); sat.add_clause(c)
def fresh():
    global top
    top+=1
    return top
for c in dep+hornclauses: clause(c)
moves={}; cert=[]
def learn(v):
    global one,two
    for perm3 in trans:
        w=v[perm3]; key=tuple(map(int,w))
        if key in moves: continue
        t=np.maximum(0,-A@w)
        assert np.any(w) and max(t)<=1
        need=np.flatnonzero(t)
        f,b,c=fresh(),fresh(),fresh()
        clause([f]+[-int(k)-1 for k in need])
        clause([-f,b])
        if one is not None:
            clause([-one,b]); clause([-one,-f,c])
        if two is not None:
            clause([-two,c]); clause([-two,-f])
        one,two=b,c; moves[key]=f
        cert.append([list(key),need.tolist()])
for e in np.eye(21,dtype=np.int64):
    learn(e); learn(-e)

masks=(69,85,85)
wallcnf=[]
for mask,side in zip(masks,walls):
    for j,(a,b) in enumerate(side):
        if mask>>j&1: wallcnf.append([a+1,b+1])
        else: wallcnf.extend([[-a-1],[-b-1]])
for c in wallcnf: clause(c)
stats=Counter(); balances=[]; obstruction=None; status="budget"; last=0
while time.monotonic()-start<210:
    sat.conf_budget(30000)
    ans=sat.solve_limited()
    if ans is None:
        stats["SAT conflict budgets"]+=1
        continue
    if not ans:
        status="UNSAT"
        break
    model=set(sat.get_model())
    supp=np.array([int(i+1 in model) for i in range(84)])
    mask=bm(np.flatnonzero(supp))
    vs=cat(mask)
    if len(vs)>=3:
        before=len(moves)
        for v in vs: learn(v)
        assert len(moves)>before
        stats["catalogue rounds"]+=1
    else:
        # A spurious Boolean support may violate a global balance. Check
        # realizability over the rationals, and verify any separator exactly.
        pos=np.flatnonzero(supp); zero=np.flatnonzero(1-supp)
        primal=linprog(np.zeros(45),A_eq=D[zero],b_eq=np.zeros(len(zero)),
                       A_ub=-D[pos],b_ub=-np.ones(len(pos)),bounds=(None,None),method="highs")
        if primal.status==2:
            lp=linprog(np.zeros(84),A_eq=np.vstack((D.T,supp)),b_eq=[0]*45+[1],
                       bounds=[(0,None) if t else (None,None) for t in supp],method="highs")
            assert lp.success
            y,d=exactvec(lp.x)
            assert not np.any(y@D) and min(y[pos])>=0 and y@supp==d
            neg=np.flatnonzero(y<0); plus=np.flatnonzero(y>0)
            for k in plus: clause([-k-1]+(neg+1).tolist())
            for k in neg: clause([-k-1]+(plus+1).tolist())
            balances.append(y.tolist()); stats["balance rounds"]+=1
        else:
            assert primal.success
            hh,d=exactvec(primal.x); S=D@hh
            assert np.all(S[zero]==0) and min(S[pos])>=d
            vs,st,replay=getmoves(supp)
            if len(vs)==3:
                for v in vs: learn(v)
                stats["mixed move rounds"]+=1
            else:
                # The support relaxation is insufficient here; do not
                # mistake its UNSAT query for a three-hive fiber.
                minslack=supp.copy(); boundcert=[]
                for k in pos:
                    q=linprog(D[k],A_eq=D[zero],b_eq=np.zeros(len(zero)),
                              A_ub=-D[pos],b_ub=-np.ones(len(pos)),bounds=(None,None),method="highs")
                    assert q.success
                    yc,den=exactvec(np.r_[q.eqlin.marginals,-q.ineqlin.marginals])
                    w=np.zeros(84,dtype=np.int64); w[zero]=yc[:len(zero)]; w[pos]=yc[len(zero):]
                    assert min(w[pos])>=0 and np.array_equal(w@D,den*D[k])
                    lb=(int(w[pos].sum())+den-1)//den
                    if lb>1:
                        minslack[k]=lb; boundcert.append([int(k),lb,den,w.tolist()])
                extra,st2,replay2=getmoves(minslack)
                if len(extra)==3:
                    # All supports with these exact bits obey the proved
                    # lower bounds. The clause excludes only this support.
                    clause([-(i+1) if b else i+1 for i,b in enumerate(supp)])
                    balances.append(dict(support=hex(mask),bounds=boundcert,u=[v.tolist() for v in extra]))
                    stats["certified raised-threshold rounds"]+=1
                else:
                    actual,ast,_=getmoves(S)
                    obstruction=dict(support=hex(mask),integer_h=hh.tolist(),
                                     boundary=(P@hh).reshape(3,8).tolist(),minimum_slacks=minslack.tolist(),
                                     actual_displacements=[v.tolist() for v in actual],actual_status=ast,
                                     relaxation_count=len(extra)+1,relaxation_status=st2)
                    (work/"support-obstruction.smt2").write_text(replay2)
                    status="support relaxation stalled"
                    break
    if sum(stats.values())>=last+200:
        last=sum(stats.values())
        print("progress",dict(stats),"moves",len(moves),flush=True)

CNF(from_clauses=clauses).to_file(str(work/"anchor.cnf"))
(work/"learned.json").write_text(json.dumps(dict(masks=masks,vertices=V,moves=cert,
                         balances=balances,status=status,obstruction=obstruction),separators=(",",":")))
if status=="UNSAT" and time.monotonic()-start<235:
    import threading
    with Solver(name="g4",bootstrap_with=clauses,with_proof=True) as pf:
        timer=threading.Timer(min(40,250-(time.monotonic()-start)),pf.interrupt); timer.start()
        try: answer=pf.solve_limited(expect_interrupt=True)
        finally: timer.cancel()
        if answer is False:
            proof=pf.get_proof(); (work/"anchor.drat").write_text("\n".join(proof)+"\n")
            print("standalone DRAT lines",len(proof),flush=True)
print("cost-13 masks",masks,"status",status,"rounds",dict(stats),"verified distinct moves",len(moves),
      "variables",top,"clauses",len(clauses),"seconds",round(time.monotonic()-start,2),flush=True)
if obstruction: print("obstruction to support-only blocking, NOT a conjecture counterexample:",obstruction)
sat.delete()
```
