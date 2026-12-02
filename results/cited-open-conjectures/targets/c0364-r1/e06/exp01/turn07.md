```python
import ctypes as C, ctypes.util, itertools as it, json, pathlib, re, tempfile, time
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import CNF

# Generalize a cost-13 result by dropping *negative* gap assumptions.
# A proof using only positive gaps covers an upward family of wall masks.
start = time.monotonic()
work = pathlib.Path(tempfile.mkdtemp(prefix="hive8cubes_", dir=".")).resolve()
print("audit directory", work, flush=True)
V = [(i,j) for j in range(9) for i in range(j+1)]
ix = {v:k for k,v in enumerate(V)}
I = [p for p in V if 0<p[0]<p[1]<8]
D=[]; edges=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            r=[0]*45
            for p,k in zip(P,(1,1,-1,-1)): r[ix[p]]=k
            D.append(r); edges.append(P[:2])
D=np.array(D,dtype=np.int64); A=D[:,[ix[p] for p in I]].copy()
assert A.shape==(84,21)
side=[[ix[0,i] for i in range(9)],[ix[i,8] for i in range(9)],[ix[i,i] for i in range(9)]]
P=np.concatenate([np.diff(np.eye(45,dtype=np.int64)[v],axis=0) for v in side])
pair={(D[a]+D[b]).tobytes():(a,b) for a,b in it.combinations(range(84),2)}
walls=[pair[(P[k+i]-P[k+i+1]).tobytes()] for k in (0,8,16) for i in range(7)]
def rational(x):
    v=[Fraction(float(z)).limit_denominator(100000) for z in x]
    d=lcm(*(q.denominator for q in v))
    return np.array([int(q*d) for q in v],dtype=object),d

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
H=hornrows(); HP=H@P
assert len(H)==8499
K=3; top=84*K; sat=Solver(name="g4"); cnf=[]
def bit(r,j):
    assert 1<=j<=K
    return 84*(int(j)-1)+int(r)+1
def new():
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
                for n in range(1,K+1):
                    for i in range(n+1):
                        for j in range(n):
                            clause(([-bit(x,i)] if i else [])+([-bit(y,n-i)] if i<n else [])+
                                   [bit(z,j+1),bit(w,n-j)])
        else: seen[key]=(a,b)
with (work/"horn.jsonl").open("x") as f:
    for row,w in zip(H,HP):
        lp=linprog(np.zeros(84),A_eq=D.T,b_eq=w,bounds=(0,None),method="highs")
        assert lp.success
        y,d=rational(lp.x)
        assert np.all(y>=0) and np.array_equal(y@D,d*w)
        nz=np.flatnonzero(y); clause(nz+1)
        print(json.dumps([row.tolist(),d,[(int(k),int(y[k])) for k in nz]]),file=f)
gap=[]
for a,b in walls:
    g=new(); gap.append(g)
    clause([-g,a+1,b+1]); clause([g,-a-1]); clause([g,-b-1])

# Check geometric symmetries on the actual Horn covectors and gap forms,
# not on the names of the partitions.
trans=[]; wallmaps=[]
hornset={r.tobytes() for r in HP}
wallmat=np.array([D[a]+D[b] for a,b in walls])
wallidx={r.tobytes():i for i,r in enumerate(wallmat)}
for pp in it.permutations(range(3)):
    def tr(p):
        i,j=p; z=[i,j-i,8-j]; a,b,_=(z[k] for k in pp)
        return a,a+b
    perm=[ix[tr(p)] for p in V]
    trans.append([I.index(tr(p)) for p in I])
    assert {r.tobytes() for r in D[:,perm]}=={r.tobytes() for r in D}
    if all(r.tobytes() in hornset for r in HP[:,perm]):
        wallmaps.append([wallidx[r.tobytes()] for r in wallmat[:,perm]])
print("verified Horn/gap symmetries",len(wallmaps),flush=True)

# Full unit-threshold indicator catalogue, plus a small two-level catalogue.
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
        idx=np.flatnonzero(((a.min(axis=1)>=-1)|(weights<=12))&(weights>0))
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
def findmoves(s):
    v=[]
    for k in (1,2):
        mask=sum(1<<int(i) for i in np.flatnonzero(s>=k))
        v.extend((mask&((1<<64)-1),mask>>64))
    v=~np.array(v,dtype=np.uint64)
    for n in (np.searchsorted(weights,9,side="right"),len(weights)):
        ok=(BITS[0,:n]&v[0])|(BITS[1,:n]&v[1])|(BITS[2,:n]&v[2])|(BITS[3,:n]&v[3])
        ids=np.flatnonzero(ok==0)[:7]
        if len(ids)>=3: break
    return [decode(codes[i]) for i in ids]

# Balanced incremental at-most-two counter. Each node records at least
# one and at least two feasible moves in its subtree.
moves=set(); logged=[]; nodes={}; base=1<<18
def learn(v):
    for perm in trans:
        w=v[perm]; key=tuple(map(int,w))
        if key in moves: continue
        t=np.maximum(0,-A@w)
        assert np.any(w) and 1<=max(t)<=K and len(moves)<base
        loc=base+len(moves); f=new(); nodes[loc]=(f,None)
        clause([f]+[-bit(k,t[k]) for k in np.flatnonzero(t)])
        moves.add(key); logged.append(key)
        while loc>1:
            parent=loc//2
            existed=parent in nodes
            if not existed: nodes[parent]=(new(),new())
            a,b=nodes[loc]; c,d=nodes[parent]
            clause([-a,c])
            if b is not None: clause([-b,d])
            if (loc^1) in nodes:
                x,y=nodes[loc^1]
                clause([-a,-x,d])
                if b is not None: clause([-b,-x])
                if y is not None: clause([-a,-y])
            if existed: break
            loc=parent
for e in np.eye(21,dtype=np.int64):
    for k in (-2,-1,1,2): learn(k*e)
for c in codes[:np.searchsorted(weights,5,side="right")]: learn(decode(c))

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
    cmds=["(set-option :timeout 1300)"]+[f"(declare-const {n} Int)" for n in ns]
    for b,a in zip(S,A):
        lhs=sm([num(b)]+[n for n,k in zip(ns,a) if k==1]); rhs=sm([n for n,k in zip(ns,a) if k==-1])
        cmds.append(f"(assert (>= {lhs} {rhs}))")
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

stats=Counter(); balances=[]; triples=[]; stalls=[]
def process(s):
    vs=findmoves(s)
    if len(vs)<3:
        small=np.flatnonzero(s<K); big=np.flatnonzero(s==K)
        lp=linprog(np.zeros(45),A_eq=D[small],b_eq=s[small],
                   A_ub=-D[big] if len(big) else None,b_ub=-s[big] if len(big) else None,
                   bounds=(None,None),method="highs")
        if lp.status==2:
            dual=linprog(np.zeros(84),A_eq=np.vstack((D.T,s)),b_eq=[0]*45+[1],
                         bounds=[(0,None) if t==K else (None,None) for t in s],method="highs")
            assert dual.success
            y,d=rational(dual.x)
            assert not np.any(y@D) and all(y[k]>=0 for k in big) and y@s==d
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
        if len(vs)<3:
            h,d=rational(lp.x); S=D@h
            assert np.all(S>=d*s) and np.array_equal(S[small],d*s[small])
            actual,ast,ar=getmoves(S)
            item=dict(levels=s.tolist(),h=h.tolist(),den=d,boundary=(P@h).reshape(3,8).tolist(),
                      relaxation_status=st,actual_status=ast,actual=[v.tolist() for v in actual])
            stalls.append(item)
            if len(actual)==2 and ast=="unsat":
                (work/f"three-{len(stalls)}.smt2").write_text(ar)
                print("three-hive model; tangent check needed",item,flush=True)
            return False
        stats["mixed"]+=1
    else: stats["catalogue"]+=1
    old=len(moves)
    for v in vs:
        assert np.all(s+A@v>=0)
        learn(v)
    assert len(moves)>old
    for perm in trans:
        U=np.array([v[perm] for v in vs[:3]])
        t=np.maximum(0,-np.min(U@A.T,axis=0))
        assert len({tuple(v) for v in U})==3 and max(t)<=K
        clause([-bit(i,t[i]) for i in np.flatnonzero(t)])
        triples.append(U.tolist())
    return True

def ass(p):
    return [g if m>>j&1 else -g for m,gg in zip(p,[gap[:7],gap[7:14],gap[14:]]) for j,g in enumerate(gg)]
def key(c):
    return tuple(sorted((1 if x>0 else -1)*(gap.index(abs(x))+1) for x in c))
cores=set()
def test(assum,secs):
    aa=set(assum)
    for c in sorted(cores,key=len):
        if set(c)<=aa: return list(c)
    end=min(start+225,time.monotonic()+secs)
    while time.monotonic()<end:
        sat.conf_budget(1800); ans=sat.solve_limited(assumptions=sorted(aa))
        if ans is None: continue
        if ans is False:
            c=tuple(sorted(sat.get_core() or [])); assert set(c)<=aa
            cores.add(c); return list(c)
        model=set(sat.get_model())
        s=np.array([sum(bit(r,k) in model for k in range(1,K+1)) for r in range(84)])
        if not process(s): break
    return None

print("setup",round(time.monotonic()-start,1),"seconds; catalogue",len(codes),flush=True)
patterns=[(69,85,85),(85,69,85),(85,85,69),(69,79,79),(69,83,91),
          (69,85,83),(69,83,85),(69,89,85)]
def cost(m):
    return sum(1 for i in range(7) for j in range(i,7) if not m&(((1<<(j-i+1))-1)<<i))
patterns=[p for p in patterns if sum(map(cost,p))==13 and max(map(cost,p))<=9]
for p in patterns:
    if time.monotonic()>start+213: break
    a=ass(p); c=test(a,9)
    if c is None:
        print("exact pattern unresolved",p,flush=True); continue
    # Seek the upward family directly; on timeout, generalize by deletion.
    pos=[v for v in a if v>0]
    broad=test(pos,34 if p==patterns[0] else 7)
    if broad is not None: c=broad
    for v in sorted(c,key=lambda x:(x>0,abs(x))):
        if time.monotonic()>start+221: break
        if v not in c: continue
        shorter=test([u for u in c if u!=v],4 if v<0 else 1.8)
        if shorter is not None: c=shorter
    print("seed",p,"generalized signed gaps",key(c),"rounds",dict(stats),
          "elapsed",round(time.monotonic()-start,1),flush=True)

# Count literal wall-mask triples, without identifying equivalent triples
# or assuming that every mask admits a Horn-strict integral boundary.
cs=np.array([cost(m) for m in range(128)])
ids=np.arange(128**3,dtype=np.int32)
a,b,c=ids&127,(ids>>7)&127,ids>>14
total=cs[a]+cs[b]+cs[c]
domain=(cs[a]<=9)&(cs[b]<=9)&(cs[c]<=9)&(total<=13)
cover=np.zeros(len(ids),dtype=bool)
minimal=[]
for core in sorted(cores,key=lambda c:(len(c),c)):
    if not any(set(cc)<=set(core) for cc in minimal): minimal.append(core)
for cc in minimal:
    for mp in wallmaps:
        pos=sum(1<<mp[gap.index(x)] for x in cc if x>0)
        neg=sum(1<<mp[gap.index(-x)] for x in cc if x<0)
        cover|=((ids&pos)==pos)&((ids&neg)==0)
print("covered ordered gap patterns (cost, covered, total):",
      [(j,int(np.sum(cover&domain&(total==j))),int(np.sum(domain&(total==j)))) for j in range(14)],flush=True)

# Independently replay the shortest implicant as RUP. Deletions can be
# ignored for RUP. Also test the empty clause when a proof-producing
# backend reports UNSAT during clause ingestion and emits no lines.
import threading, hashlib
proved=[]
for z,cc in enumerate(minimal[:3]):
    if time.monotonic()>start+264: break
    problem=cnf+[[v] for v in cc]
    target=work/f"core{z}"
    CNF(from_clauses=problem).to_file(str(target)+".cnf")
    with Solver(name="g4",bootstrap_with=problem,with_proof=True) as pf:
        tm=threading.Timer(min(10,max(1,start+268-time.monotonic())),pf.interrupt); tm.start()
        try: answer=pf.solve_limited(expect_interrupt=True)
        finally: tm.cancel()
        if answer is not False: continue
        proof=pf.get_proof() or []
    lines=[r for r in proof if r.strip() and not r.startswith("d")]
    if not lines or lines[-1].strip()!="0": lines.append("0")
    good=True
    with Solver(name="m22",bootstrap_with=problem) as check:
        for idx,line in enumerate(lines):
            if time.monotonic()>start+279: good=False; break
            vals=list(map(int,line.split())); assert vals[-1]==0
            cl=vals[:-1]
            propagated,_=check.propagate(assumptions=[-x for x in cl])
            if propagated: good=False; break
            check.add_clause(cl)
    blob=("\n".join(lines)+"\n").encode()
    pathlib.Path(str(target)+".rup").write_bytes(blob)
    print("proof",key(cc),"additions",len(lines),"independent RUP check",good,
          "sha256",hashlib.sha256(blob).hexdigest(),flush=True)
    if good: proved.append(key(cc))
CNF(from_clauses=cnf).to_file(str(work/"base.cnf"))
(work/"audit.json").write_text(json.dumps(dict(V=V,D=D.tolist(),walls=walls,moves=logged,triples=triples,
    balances=balances,cores=[key(c) for c in minimal],rup_checked=proved,wallmaps=wallmaps,
    stalls=stalls),separators=(",",":")))
print("minimal cubes",len(minimal),"size distribution",sorted(Counter(map(len,minimal)).items()),
      "independently RUP-checked cubes",proved,"stalls",len(stalls),
      "exactly verified moves",len(moves),"rounds",dict(stats),flush=True)
sat.delete()
```
