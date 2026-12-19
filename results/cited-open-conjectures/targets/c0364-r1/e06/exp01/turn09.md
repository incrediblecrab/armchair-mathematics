```python
import ctypes as C, ctypes.util, itertools as it, json, pathlib, re, tempfile, threading, time
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import ITotalizer
from pysat.formula import CNF

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8ascent_",dir=".")).resolve()
print("audit directory",work,flush=True)

# Test the following sufficient implication at ARBITRARY integer anchors:
# either three other hives exist, or an integer move strictly increases
# the sum of the interior heights. A finite fiber has a maximizer, so the
# implication forces >=4 hives in that fiber, including from every other
# anchor. No inference about planar interior points from extrema is needed.
V=[(i,j) for j in range(9) for i in range(j+1)]
ix={v:k for k,v in enumerate(V)}
I=[p for p in V if 0<p[0]<p[1]<8]
D=[]; edges=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(v in ix for v in P):
            r=[0]*45
            for v,w in zip(P,(1,1,-1,-1)): r[ix[v]]=w
            D.append(r); edges.append(P[:2])
D=np.array(D,dtype=np.int64); A=D[:,[ix[v] for v in I]].copy()
sides=[[ix[0,i] for i in range(9)],[ix[i,8] for i in range(9)],[ix[i,i] for i in range(9)]]
P=np.concatenate([np.diff(np.eye(45,dtype=np.int64)[v],axis=0) for v in sides])
pair={(D[a]+D[b]).tobytes():(a,b) for a,b in it.combinations(range(84),2)}
walls=[pair[(P[k+i]-P[k+i+1]).tobytes()] for k in (0,8,16) for i in range(7)]
assert A.shape==(84,21)
def rat(x):
    v=[Fraction(float(z)).limit_denominator(100000) for z in x]
    d=lcm(*(q.denominator for q in v))
    return np.array([int(q*d) for q in v],dtype=object),d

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
                for m,c in cnt.items():
                    if c==1:
                        h=np.zeros(24,dtype=np.int64)
                        h[list(B)]=1; h[[8+j for j in sh[m]]]=1; h[[16+j for j in K]]=-1
                        rows.append(h)
    return np.array(rows)
H=horns()
assert len(H)==8499
K=3; top=84*K; sat=Solver(name="g4"); cnf=[]
def bit(r,j):
    assert 1<=j<=K
    return 84*(int(j)-1)+int(r)+1
def fresh():
    global top
    top+=1
    return top
def clause(c):
    c=list(map(int,c)); cnf.append(c); sat.add_clause(c)
for r in range(84):
    for j in range(2,K+1): clause([-bit(r,j),bit(r,j-1)])
for p in I:
    seen={}
    for a,b in it.combinations([r for r,e in enumerate(edges) if p in e],2):
        key=(D[a]+D[b]).tobytes()
        if key in seen:
            c,d=seen[key]
            for x,y,z,w in ((a,b,c,d),(c,d,a,b)):
                for n in range(1,2*K):
                    for i in range(max(0,n-K),min(K,n)+1):
                        for j in range(max(0,n-K),min(K,n)):
                            clause(([-bit(x,i)] if i else [])+([-bit(y,n-i)] if i<n else [])+
                                   [bit(z,j+1),bit(w,n-j)])
        else: seen[key]=(a,b)
with (work/"horn.jsonl").open("x") as f:
    for row,w in zip(H,H@P):
        lp=linprog(np.zeros(84),A_eq=D.T,b_eq=w,bounds=(0,None),method="highs")
        assert lp.success
        y,d=rat(lp.x)
        assert np.all(y>=0) and np.array_equal(y@D,d*w)
        nz=np.flatnonzero(y); clause(nz+1)
        print(json.dumps([row.tolist(),d,[(int(k),int(y[k])) for k in nz]]),file=f)

# e(i,j) means the indicated pair of partition parts is equal.
# Forward implications suffice for necessary at-most constraints.
eq=[]; gaps=[]; side_eq=[]
for side in range(3):
    se=[]
    for i in range(7):
        need=set()
        for j in range(i,7):
            need.update(1+k for k in walls[7*side+j])
            e=fresh(); clause([e,*sorted(need)])
            for k in need: clause([-e,-k])
            eq.append(e); se.append(e)
            if i==j: gaps.append(-e)
    side_eq.append(se)
def counter(xs,b):
    global top
    with ITotalizer(lits=xs,ubound=b,top_id=top) as q:
        top=q.top_id
        for c in q.cnf.clauses: clause(c)
        return list(q.rhs)
for se in side_eq: clause([-counter(se,9)[9]])
rhs=counter(eq,13)

trans=[]
for pp in it.permutations(range(3)):
    v=[]
    for i,j in I:
        b=[i,j-i,8-j]; a,c,_=(b[k] for k in pp)
        v.append(I.index((a,a+c)))
    trans.append(v)
moves=set(); logged=[]; nodes={}; base=1<<19; count=0
def learn(v):
    global count
    for perm in trans:
        w=v[perm]; key=tuple(map(int,w))
        if key in moves: continue
        t=np.maximum(0,-A@w)
        assert np.any(w) and 1<=max(t)<=K
        neg=[-bit(k,t[k]) for k in np.flatnonzero(t)]
        moves.add(key); logged.append(key)
        if sum(key)>0:
            clause(neg)
            continue
        assert count<base
        loc=base+count; count+=1
        f=fresh(); nodes[loc]=(f,None)
        clause([f,*neg])
        while loc>1:
            parent=loc//2; existed=parent in nodes
            if not existed: nodes[parent]=(fresh(),fresh())
            a,b=nodes[loc]; c,d=nodes[parent]
            clause([-a,c])
            if b is not None: clause([-b,d])
            if loc^1 in nodes:
                x,y=nodes[loc^1]; clause([-a,-x,d])
                if b is not None: clause([-b,-x])
                if y is not None: clause([-a,-y])
            if existed: break
            loc=parent

def halves(M):
    q=np.zeros((1,84),dtype=np.int8)
    for v in M.T: q=np.concatenate((q,q+v))
    return q
L,R=halves(A[:,:11].astype(np.int8)),halves(A[:,11:].astype(np.int8))
bins=[]
for j in range(0,len(R),4):
    q=(R[j:j+4,None,:]+L[None,:,:]).reshape(-1,84)
    for sign in (1,-1):
        a=q if sign==1 else -q
        t=np.maximum(0,-a); weights=t.sum(axis=1)
        idx=np.flatnonzero(((a.min(axis=1)>=-1)|(weights<=13))&(weights>0))
        rec=np.empty(len(idx),dtype=[("c","i4"),("w","u1"),("b","<u8",(4,))])
        rec["c"]=(j*len(L)+idx)*sign; rec["w"]=weights[idx]
        for k in (1,2):
            pack=np.zeros((len(idx),16),dtype="u1")
            pack[:,:11]=np.packbits(t[idx]>=k,axis=1,bitorder="little")
            rec["b"][:,2*k-2:2*k]=pack.view("<u8")
        bins.append(rec)
catalog=np.concatenate(bins); del bins
catalog=catalog[np.argsort(catalog["w"],kind="stable")]
codes=catalog["c"].copy(); BITS=catalog["b"].T.copy(); weights=catalog["w"].copy(); del catalog
def decode(c):
    c=int(c)
    return np.array([((abs(c)>>i)&1)*(1 if c>0 else -1) for i in range(21)])
for c in codes[:np.searchsorted(weights,10,side="right")]: learn(decode(c))
for e in np.eye(21,dtype=np.int64):
    for k in (-3,-2,2,3): learn(k*e)
def findmoves(s):
    v=[]
    for k in (1,2):
        mask=sum(1<<int(i) for i in np.flatnonzero(s>=k))
        v.extend((mask&((1<<64)-1),mask>>64))
    v=~np.array(v,dtype=np.uint64)
    for n in (np.searchsorted(weights,13,side="right"),len(weights)):
        ok=(BITS[0,:n]&v[0])|(BITS[1,:n]&v[1])|(BITS[2,:n]&v[2])|(BITS[3,:n]&v[3])
        good=ok==0
        pos=np.flatnonzero(good&(codes[:n]>0))[:6]
        neg=np.flatnonzero(good&(codes[:n]<0))[:6]
        if len(pos) or len(neg)>=3:
            return [decode(codes[i]) for i in it.chain(pos,neg)]
    return []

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
    cmds=["(set-option :timeout 1500)"]+[f"(declare-const {n} Int)" for n in ns]
    for b,a in zip(S,A):
        lhs=sm([num(b)]+[n for n,k in zip(ns,a) if k==1]); rhs0=sm([n for n,k in zip(ns,a) if k==-1])
        cmds.append(f"(assert (>= {lhs} {rhs0}))")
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
        if sum(v)>0: break
    zx(ctx)
    return out,st,"\n".join(cmds)+"\n(check-sat)\n"

stats=Counter(); balances=[]; triples=[]; stalls=[]
def enough(vs):
    return len(vs)>=3 or any(sum(v)>0 for v in vs)
def process(s):
    vs=findmoves(s)
    if not vs:
        lo=np.flatnonzero(s<K); hi=np.flatnonzero(s==K)
        lp=linprog(np.zeros(45),A_eq=D[lo],b_eq=s[lo],
                   A_ub=-D[hi] if len(hi) else None,b_ub=-s[hi] if len(hi) else None,
                   bounds=(None,None),method="highs")
        if lp.status==2:
            dual=linprog(np.zeros(84),A_eq=np.vstack((D.T,s)),b_eq=[0]*45+[1],
                         bounds=[(0,None) if t==K else (None,None) for t in s],method="highs")
            assert dual.success
            y,d=rat(dual.x)
            assert not np.any(y@D) and all(y[k]>=0 for k in hi) and y@s==d
            bound=s.copy(); margin=int(y@s)
            for k in sorted(np.flatnonzero(y),key=lambda j:abs(y[j])):
                if y[k]>0:
                    step=min(int(s[k]),(margin-1)//int(y[k]))
                    bound[k]-=step; margin-=step*int(y[k])
                else:
                    step=min(K-1-int(s[k]),(margin-1)//int(-y[k]))
                    bound[k]+=step; margin-=step*int(-y[k])
            assert y@bound==margin>0
            clause([-bit(k,bound[k]) for k in np.flatnonzero(y>0) if bound[k]]+
                   [bit(k,bound[k]+1) for k in np.flatnonzero(y<0)])
            balances.append([y.tolist(),bound.tolist()]); stats["balance"]+=1
            return True
        assert lp.success
        vs,st,replay=getmoves(s)
        if not enough(vs):
            h,d=rat(lp.x); S=D@h
            assert np.all(S>=d*s) and np.array_equal(S[lo],d*s[lo])
            actual,ast,ar=getmoves(S)
            item=dict(levels=s.tolist(),h=h.tolist(),den=d,boundary=(P@h).reshape(3,8).tolist(),
                      relaxation_status=st,actual_status=ast,actual=[v.tolist() for v in actual])
            stalls.append(item)
            if len(actual)==2 and ast=="unsat" and not enough(actual):
                (work/f"three-{len(stalls)}.smt2").write_text(ar)
                print("three-hive model",item,flush=True)
            return False
        stats["mixed"]+=1
    else: stats["catalogue"]+=1
    old=len(moves)
    for v in vs:
        assert np.all(s+A@v>=0)
        learn(v)
    assert len(moves)>old
    if not any(sum(v)>0 for v in vs):
        for perm in trans:
            U=np.array([v[perm] for v in vs[:3]])
            t=np.maximum(0,-np.min(U@A.T,axis=0))
            assert len({tuple(v) for v in U})==3 and max(t)<=K
            clause([-bit(i,t[i]) for i in np.flatnonzero(t)])
            triples.append(U.tolist())
    return True

def run(name,aa,sec):
    initial=stats.copy(); end=min(start+234,time.monotonic()+sec); st="budget"
    while time.monotonic()<end:
        sat.conf_budget(1800); ans=sat.solve_limited(assumptions=aa)
        if ans is None: continue
        if ans is False: st="UNSAT"; break
        m=set(sat.get_model())
        s=np.array([sum(bit(r,k) in m for k in range(1,K+1)) for r in range(84)])
        if not process(s): st="unresolved"; break
    print(name,st,"rounds",dict(stats-initial),"moves",len(moves),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    return st
def maskass(p):
    return [g if b>>j&1 else -g for k,b in enumerate(p) for j,g in enumerate(gaps[7*k:7*k+7])]
print("setup",round(time.monotonic()-start,1),"seconds; initial moves",len(moves),flush=True)
out={}; unsats=[]
seed=maskass((69,85,85))
out["seed13"]=run("cost-13 seed",seed,8)
if out["seed13"]=="UNSAT": unsats.append(("seed13",seed))
out["all13"]=run("all costs <=13",[-rhs[13]],24)
best=-1
if out["all13"]=="UNSAT":
    best=13
else:
    for j in (0,2,4,6,8,10,12,13):
        if time.monotonic()>start+226: break
        st=run("all costs <="+str(j),[-rhs[j]],min(85,30+5*j))
        out[str(j)]=st
        if st=="UNSAT": best=j
        else:
            if j>0 and best<j-1 and time.monotonic()<start+227:
                st=run("all costs <="+str(j-1),[-rhs[j-1]],48)
                out[str(j-1)]=st
                if st=="UNSAT": best=j-1
            break
if best>=0: unsats.insert(0,("cost-at-most-"+str(best),[-rhs[best]]))
if best<13 and time.monotonic()<start+219:
    j=min(13,best+2)
    for m in (127,125,119,123):
        if time.monotonic()>start+221: break
        ass=[-rhs[j],*[gaps[i] for i in range(7) if m>>i&1]]
        name=f"cost{j}-lambda-contains-{m}"
        out[name]=run(name,ass,17)
        if out[name]=="UNSAT": unsats.append((name,ass))

proved=[]
import hashlib
for name,ass in unsats[:2]:
    if time.monotonic()>start+272: break
    problem=cnf+[[a] for a in ass]
    CNF(from_clauses=problem).to_file(str(work/(name+".cnf")))
    with Solver(name="g4",bootstrap_with=problem,with_proof=True) as pf:
        tm=threading.Timer(min(19,max(1,start+271-time.monotonic())),pf.interrupt); tm.start()
        try: answer=pf.solve_limited(expect_interrupt=True)
        finally: tm.cancel()
        if answer is not False: continue
        lines=[r for r in pf.get_proof() or [] if r.strip() and not r.startswith("d")]
    if not lines or lines[-1].strip()!="0": lines.append("0")
    blob=("\n".join(lines)+"\n").encode()
    (work/(name+".rup")).write_bytes(blob)
    good=True
    with Solver(name="m22",bootstrap_with=problem) as check:
        for line in lines:
            if time.monotonic()>start+279: good=False; break
            cl=list(map(int,line.split())); assert cl.pop()==0
            ok,_=check.propagate(assumptions=[-x for x in cl])
            if ok: good=False; break
            check.add_clause(cl)
    if good: proved.append(name)
    print("proof",name,"additions",len(lines),"independently RUP-checked",good,
          "sha256",hashlib.sha256(blob).hexdigest(),flush=True)
CNF(from_clauses=cnf).to_file(str(work/"base.cnf"))
(work/"audit.json").write_text(json.dumps(dict(V=V,D=D.tolist(),walls=walls,rhs=rhs,moves=logged,
    triples=triples,balances=balances,queries=out,unsats=unsats,checked=proved,stalls=stalls),separators=(",",":")))
print("largest all-pattern cost bound",best,"checked proofs",proved,"stalls",len(stalls),
      "cost outcomes",out,"clauses",len(cnf),flush=True)
sat.delete()
```
