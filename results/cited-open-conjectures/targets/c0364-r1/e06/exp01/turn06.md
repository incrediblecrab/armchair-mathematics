```python
import ctypes as C, ctypes.util, hashlib, itertools as it, json, pathlib, re, tempfile, threading, time
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import CNF

start=time.monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8levels_",dir=".")).resolve()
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
                for m,count in cnt.items():
                    if count==1:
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
            # Equality of the two sums, truncated only at the tested level.
            for x,y,z,w in ((a,b,c,d),(c,d,a,b)):
                for n in range(1,K+1):
                    for i in range(n+1):
                        for j in range(n):
                            clause(([-bit(x,i)] if i else [])+([-bit(y,n-i)] if i<n else [])+
                                   [bit(z,j+1),bit(w,n-j)])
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
gaps=[]
for wall in walls:
    gg=[]
    for a,b in wall:
        g=fresh(); gg.append(g)
        clause([-g,a+1,b+1]); clause([g,-a-1]); clause([g,-b-1])
    gaps.append(gg)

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
        t=np.maximum(0,-a)
        weights=t.sum(axis=1)
        idx=np.flatnonzero((weights<=11)&(weights>0))
        nums=(j*len(L)+idx)*sign
        rec=np.empty(len(idx),dtype=[("c","i4"),("w","u1"),("b","<u8",(4,))])
        rec["c"]=nums; rec["w"]=weights[idx]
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
    for stop in (5,8,11):
        n=np.searchsorted(weights,stop,side="right")
        ok=(BITS[0,:n]&v[0])|(BITS[1,:n]&v[1])|(BITS[2,:n]&v[2])|(BITS[3,:n]&v[3])
        ids=np.flatnonzero(ok==0)[:7]
        if len(ids)>=3: return [decode(codes[i]) for i in ids]
    return [decode(codes[i]) for i in ids]

trans=[]
for pp in it.permutations(range(3)):
    v=[]
    for i,j in I:
        b=[i,j-i,8-j]; a,c,_=(b[k] for k in pp)
        v.append(I.index((a,a+c)))
    trans.append(v)
moves=set(); logged=[]; one=two=None
def learn(v):
    global one,two
    for pp in trans:
        w=v[pp]; key=tuple(map(int,w))
        if key in moves: continue
        t=np.maximum(0,-A@w)
        assert np.any(w) and 1<=max(t)<=K
        f,b,c=fresh(),fresh(),fresh()
        clause([f]+[-bit(i,t[i]) for i in np.flatnonzero(t)])
        clause([-f,b])
        if one is not None: clause([-one,b]); clause([-one,-f,c])
        if two is not None: clause([-two,c]); clause([-two,-f])
        one,two=b,c; moves.add(key); logged.append(key)
for e in np.eye(21,dtype=np.int64):
    for k in (-2,-1,1,2): learn(k*e)
for c in codes[:min(400,np.searchsorted(weights,5,side="right"))]: learn(decode(c))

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
    cmds=["(set-option :timeout 1600)"]+[f"(declare-const {n} Int)" for n in ns]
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
        # Either verify one global slack balance refuting this Boolean
        # model, or construct three actual moves at these thresholds.
        small=np.flatnonzero(s<K); big=np.flatnonzero(s==K)
        lp=linprog(np.zeros(45),A_eq=D[small],b_eq=s[small],
                   A_ub=-D[big] if len(big) else None,b_ub=-s[big] if len(big) else None,
                   bounds=(None,None),method="highs")
        if lp.status==2:
            dual=linprog(np.zeros(84),A_eq=np.vstack((D.T,s)),b_eq=[0]*45+[1],
                         bounds=[(0,None) if t==K else (None,None) for t in s],method="highs")
            assert dual.success
            y,d=rat(dual.x)
            assert not np.any(y@D) and all(y[k]>=0 for k in big) and y@s==d
            # Relax lower and upper bounds as much as possible while
            # retaining a strictly positive lower bound for y.slack = 0.
            bound=s.copy(); margin=int(y@s)
            for k in sorted(np.flatnonzero(y),key=lambda j:abs(y[j])):
                if y[k]>0:
                    step=min(int(s[k]),(margin-1)//int(y[k]))
                    bound[k]-=step; margin-=step*int(y[k])
                else:
                    step=min(K-1-int(s[k]),(margin-1)//int(-y[k]))
                    bound[k]+=step; margin-=step*int(-y[k])
            assert y@bound==margin>0
            c=[-bit(k,bound[k]) for k in np.flatnonzero(y>0) if bound[k]]
            c += [bit(k,bound[k]+1) for k in np.flatnonzero(y<0)]
            clause(c); balances.append([y.tolist(),bound.tolist()]); stats["balance"]+=1
            return True
        assert lp.success
        vs,st,replay=getmoves(s)
        if len(vs)<3:
            h,d=rat(lp.x); S=D@h
            assert np.all(S>=d*s) and np.array_equal(S[small],d*s[small])
            actual,ast,ar=getmoves(S)
            item=dict(levels=s.tolist(),h=h.tolist(),den=d,boundary=(P@h).reshape(3,8).tolist(),
                      relaxation_status=st,actual_status=ast,actual=[v.tolist() for v in actual])
            stalls.append(item)
            if len(actual)==2 and ast=="unsat":
                (work/f"three-hives-{len(stalls)}.smt2").write_text(ar)
                print("three-hive boundary for tangent test",item,flush=True)
            return False
        stats["mixed"]+=1
    else: stats["catalogue"]+=1
    old=len(moves)
    for v in vs:
        assert np.all(s+A@v>=0)
        learn(v)
    assert len(moves)>old
    for pp in trans:
        U=np.array([v[pp] for v in vs[:3]])
        t=np.maximum(0,-np.min(U@A.T,axis=0))
        assert len({tuple(v) for v in U})==3 and max(t)<=K
        clause([-bit(i,t[i]) for i in np.flatnonzero(t)])
        triples.append(U.tolist())
    return True

def cost(mask):
    return sum((j-i+1) for i in range(7) for j in [i] if False) + sum(
        1 for i in range(7) for j in range(i,7) if not (mask & (((1<<(j-i+1))-1)<<i)))
def assumptions(masks):
    return [g if m>>j&1 else -g for m,gg in zip(masks,gaps) for j,g in enumerate(gg)]
def pats(exact):
    # No permutation of the input partitions is assumed by these counts.
    ps=[(69,b,c) for b in range(128) for c in range(128)
        if max(cost(69),cost(b),cost(c))<=9 and
        (7+cost(b)+cost(c)==13 if exact else 7+cost(b)+cost(c)<13)]
    return sorted(ps,key=lambda p:(p[1]!=85,p[2]!=85,abs(cost(p[1])-cost(p[2])),p[1:]))
print("setup seconds",round(time.monotonic()-start,1),"catalogue",len(codes),
      "initial moves",len(moves),flush=True)
cores=[]; runs={}; hard=[]
for name,patterns,deadline in [("cost13",pats(True),start+162),("lower",pats(False),start+216)]:
    solved=[]; explicit=0
    for pat in patterns:
        ass=assumptions(pat); mask=frozenset(ass)
        if any(c<=mask for c in cores):
            solved.append(pat); continue
        if time.monotonic()>deadline: break
        until=min(deadline,time.monotonic()+2.8)
        while time.monotonic()<until:
            sat.conf_budget(3000)
            ans=sat.solve_limited(assumptions=ass)
            if ans is None: continue
            if ans is False:
                core=frozenset(sat.get_core() or [])
                assert core<=mask
                cores.append(core); solved.append(pat); explicit+=1
                break
            model=set(sat.get_model())
            s=np.array([sum(bit(r,k) in model for k in range(1,K+1)) for r in range(84)])
            if not process(s):
                hard.append(pat); break
    covered=[p for p in patterns if any(c<=frozenset(assumptions(p)) for c in cores)]
    runs[name]=dict(total=len(patterns),covered=covered,explicit=explicit)
    print(name,"covered",len(covered),"/",len(patterns),"new explicit cores",explicit,
          "rounds",dict(stats),"moves",len(moves),"elapsed",round(time.monotonic()-start,1),flush=True)

# Compress all learned UNSAT claims into one ordinary, assumption-free
# proof target: some covered core must hold. No core is asserted as a lemma.
minimal=[]
for core in sorted(set(cores),key=lambda x:(len(x),sorted(x))):
    if not any(c<=core for c in minimal): minimal.append(core)
def aggregate(cc):
    extra=[]; sels=[]
    for j,core in enumerate(cc,top+1):
        sels.append(j)
        for lit in sorted(core): extra.append([-j,lit])
    return cnf+extra+[sels]
CNF(from_clauses=cnf).to_file(str(work/"base.cnf"))
proved=0
if minimal:
    for label,cc,secs in [("all-cores",minimal,35),("one-core",minimal[:1],9)]:
        prob=aggregate(cc)
        CNF(from_clauses=prob).to_file(str(work/(label+".cnf")))
        with Solver(name="g4",bootstrap_with=prob,with_proof=True) as pf:
            timer=threading.Timer(secs,pf.interrupt); timer.start()
            try: answer=pf.solve_limited(expect_interrupt=True)
            finally: timer.cancel()
            if answer is False:
                proof=pf.get_proof(); data=("\n".join(proof)+"\n").encode()
                (work/(label+".drat")).write_bytes(data)
                proved=len(cc)
                print("standalone proof",label,"cores",proved,"lines",len(proof),
                      "sha256",hashlib.sha256(data).hexdigest(),flush=True)
                break
(work/"audit.json").write_text(json.dumps(dict(V=V,D=D.tolist(),walls=walls,levels=K,
    moves=logged,triples=triples,balances=balances,cores=[sorted(c) for c in minimal],
    standalone_cores=proved,runs=runs,stalls=stalls),separators=(",",":")))
print("core sizes",sorted(Counter(map(len,minimal)).items()),"standalone cores",proved,
      "unresolved realized level-models",len(stalls),"clauses",len(cnf),flush=True)
sat.delete()
```
