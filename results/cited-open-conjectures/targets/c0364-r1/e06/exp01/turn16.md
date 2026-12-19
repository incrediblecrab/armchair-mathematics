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
work=pathlib.Path(tempfile.mkdtemp(prefix="hive8middle_",dir=".")).resolve()
print("audit directory",work,flush=True)

# If a fiber has exactly three integer hives, its MIDDLE hive in any
# strict total order has at most one move in each direction. Two moves
# of the same sign eliminate that anchor. If all possible middle anchors
# are eliminated, no three-hive fiber exists. Fibers of size >=4 already
# meet the arbitrary-anchor hypothesis, regardless of which hive is chosen.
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
def rational(x):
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
H=horns(); assert len(H)==8499
K=3; top=84*K; sat=Solver(name="g4"); cnf=[]
def bit(r,j):
    assert 1<=j<=K
    return 84*(int(j)-1)+int(r)+1
def fresh():
    global top
    top+=1
    return top
def cl(c):
    c=list(map(int,c)); cnf.append(c); sat.add_clause(c)
for r in range(84):
    for j in range(2,K+1): cl([-bit(r,j),bit(r,j-1)])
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
                            cl(([-bit(x,i)] if i else [])+([-bit(y,n-i)] if i<n else [])+
                               [bit(z,j+1),bit(w,n-j)])
        else: seen[key]=(a,b)
with (work/"horn.jsonl").open("x") as f:
    for row,w in zip(H,H@P):
        lp=linprog(np.zeros(84),A_eq=D.T,b_eq=w,bounds=(0,None),method="highs")
        assert lp.success
        y,d=rational(lp.x)
        assert np.all(y>=0) and np.array_equal(y@D,d*w)
        nz=np.flatnonzero(y); cl(nz+1)
        print(json.dumps([row.tolist(),d,[(int(k),int(y[k])) for k in nz]]),file=f)
gap=[]
for a,b in walls:
    g=fresh(); gap.append(g); cl([-g,a+1,b+1]); cl([g,-a-1]); cl([g,-b-1])
trans=[]; wallmaps=[]
di={r.tobytes():k for k,r in enumerate(D)}
WM=np.array([D[a]+D[b] for a,b in walls])
wi={r.tobytes():k for k,r in enumerate(WM)}
HP=H@P; hset={r.tobytes() for r in HP}
for pp in it.permutations(range(3)):
    def tr(p):
        i,j=p; z=[i,j-i,8-j]; a,b,_=(z[k] for k in pp)
        return a,a+b
    perm=[ix[tr(p)] for p in V]
    trans.append([I.index(tr(p)) for p in I])
    assert {r.tobytes() for r in HP[:,perm]}==hset
    wallmaps.append([wi[r.tobytes()] for r in WM[:,perm]])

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
        sel=np.flatnonzero(((a.min(axis=1)>=-1)|(weights<=13))&(weights>0))
        rec=np.empty(len(sel),dtype=[("c","i4"),("w","u1"),("b","<u8",(4,))])
        rec["c"]=(j*len(L)+sel)*sign; rec["w"]=weights[sel]
        for k in (1,2):
            pack=np.zeros((len(sel),16),dtype="u1")
            pack[:,:11]=np.packbits(t[sel]>=k,axis=1,bitorder="little")
            rec["b"][:,2*k-2:2*k]=pack.view("<u8")
        bins.append(rec)
catalog=np.concatenate(bins); del bins
catalog=catalog[np.argsort(catalog["w"],kind="stable")]
codes=catalog["c"].copy(); BITS=catalog["b"].T.copy(); weights=catalog["w"].copy(); del catalog
def decode(c):
    c=int(c)
    return np.array([((abs(c)>>i)&1)*(1 if c>0 else -1) for i in range(21)])
def sign(v):
    x=int(v.sum()) or int(v[np.flatnonzero(v)[0]])
    return int(x>0)
def findmoves(s):
    v=[]
    for k in (1,2):
        mask=sum(1<<int(i) for i in np.flatnonzero(s>=k))
        v.extend((mask&((1<<64)-1),mask>>64))
    v=~np.array(v,dtype=np.uint64)
    for n in (np.searchsorted(weights,12,side="right"),len(weights)):
        ok=((BITS[0,:n]&v[0])|(BITS[1,:n]&v[1])|(BITS[2,:n]&v[2])|(BITS[3,:n]&v[3]))==0
        plus=np.flatnonzero(ok&(codes[:n]>0))[:6]; minus=np.flatnonzero(ok&(codes[:n]<0))[:6]
        if max(len(plus),len(minus))>=2:
            return [decode(codes[i]) for i in it.chain(plus,minus)]
    return []

moves=set(); logged=[]; trees=[{},{}]; counts=[0,0]; pairs=[]; balances=[]; base=1<<20
def learn(v):
    for perm in trans:
        w=v[perm]; key=tuple(map(int,w))
        if key in moves: continue
        t=np.maximum(0,-A@w); o=sign(w)
        assert np.any(w) and 1<=max(t)<=K and counts[o]<base
        loc=base+counts[o]; counts[o]+=1
        T=trees[o]; f=fresh(); T[loc]=f
        cl([f]+[-bit(k,t[k]) for k in np.flatnonzero(t)])
        moves.add(key); logged.append(key)
        while loc>1:
            par=loc//2; existed=par in T
            if not existed: T[par]=fresh()
            cl([-T[loc],T[par]])
            if (loc^1) in T: cl([-T[loc],-T[loc^1]])
            if existed: break
            loc=par
def learnpair(v,w):
    for perm in trans:
        a,b=v[perm],w[perm]
        if sign(a)!=sign(b): continue
        assert np.any(a!=b)
        t=np.maximum(0,np.maximum(-A@a,-A@b))
        cl([-bit(k,t[k]) for k in np.flatnonzero(t)])
        pairs.append([a.tolist(),b.tolist()])
for c in codes[:np.searchsorted(weights,8,side="right")]: learn(decode(c))
for e in np.eye(21,dtype=np.int64):
    for k in (-2,2,-3,3): learn(k*e)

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
        left=sm([num(b)]+[n for n,k in zip(ns,a) if k==1]); right=sm([n for n,k in zip(ns,a) if k==-1])
        cmds.append(f"(assert (>= {left} {right}))")
    def exc(v): return "(assert (or "+" ".join(f"(distinct {n} {num(k)})" for n,k in zip(ns,v))+"))"
    cmds.append(exc([0]*21)); ev("\n".join(cmds)); out=[]; st=""
    for _ in range(3):
        st=ev("(check-sat)")
        if st!="sat": break
        val=ev("(get-value ("+" ".join(ns)+"))")
        pairs0=re.findall(r"\((x\d+)\s+(-?\d+|\(-\s+\d+\))\)",val)
        assert [x for x,y in pairs0]==ns
        v=np.array([int(y if "(" not in y else "-"+y.split()[1][:-1]) for x,y in pairs0])
        assert min(S+A@v)>=0 and np.any(v) and all(np.any(w!=v) for w in out)
        out.append(v); cmds.append(exc(v)); ev(cmds[-1])
    zx(ctx)
    return out,st,"\n".join(cmds)+"\n(check-sat)\n"

stats=Counter(); stalls=[]
def process(s):
    vs=findmoves(s)
    if not vs:
        lo=np.flatnonzero(s<K); hi=np.flatnonzero(s==K)
        dual=linprog(np.zeros(84),A_eq=np.vstack((D.T,s)),b_eq=[0]*45+[1],
                     bounds=[(0,None) if t==K else (None,None) for t in s],method="highs")
        if dual.success:
            y,d=rational(dual.x)
            assert not any(y@D) and all(y[k]>=0 for k in hi) and y@s==d
            bound=s.copy(); margin=int(y@s)
            for k in sorted(np.flatnonzero(y),key=lambda j:abs(y[j])):
                if y[k]>0:
                    step=min(int(s[k]),(margin-1)//int(y[k])); bound[k]-=step; margin-=step*int(y[k])
                else:
                    step=min(K-1-int(s[k]),(margin-1)//int(-y[k])); bound[k]+=step; margin+=step*int(y[k])
            assert y@bound==margin>0
            cl([-bit(k,bound[k]) for k in np.flatnonzero(y>0) if bound[k]]+
               [bit(k,bound[k]+1) for k in np.flatnonzero(y<0)])
            balances.append([y.tolist(),bound.tolist()]); stats["balance"]+=1
            return True
        assert dual.status==2
        vs,st,replay=getmoves(s)
        if max(Counter(map(sign,vs)).values(),default=0)<2:
            lp=linprog(np.zeros(45),A_eq=D[lo],b_eq=s[lo],
                       A_ub=-D[hi] if len(hi) else None,b_ub=-s[hi] if len(hi) else None,
                       bounds=(None,None),method="highs")
            assert lp.success
            h,d=rational(lp.x); S=D@h
            assert np.all(S>=d*s) and np.array_equal(S[lo],d*s[lo])
            actual,ast,ar=getmoves(S)
            item=dict(h=h.tolist(),den=d,boundary=(P@h).reshape(3,8).tolist(),actual=[v.tolist() for v in actual],status=ast)
            stalls.append(item)
            if len(actual)==2 and ast=="unsat":
                (work/f"three-{len(stalls)}.smt2").write_text(ar)
                print("three-hive model",item,flush=True)
            return False
        stats["mixed"]+=1
    else: stats["catalogue"]+=1
    before=len(moves)
    for v in vs:
        assert np.all(s+A@v>=0)
        learn(v)
    assert len(moves)>before
    for o in (0,1):
        vv=[v for v in vs if sign(v)==o]
        if len(vv)>=2: learnpair(vv[0],vv[1])
    return True

def pos(p): return [g for k,m in enumerate(p) for j,g in enumerate(gap[7*k:7*k+7]) if m>>j&1]
def neg(p,sides): return [-g for k,m in enumerate(p) if k in sides for j,g in enumerate(gap[7*k:7*k+7]) if not m>>j&1]
cores=set()
def test(aa,secs):
    aa=set(aa)
    for c in sorted(cores,key=len):
        if c<=aa: return c
    end=min(start+229,time.monotonic()+secs)
    while time.monotonic()<end:
        sat.conf_budget(1900); ans=sat.solve_limited(assumptions=sorted(aa))
        if ans is None: continue
        if ans is False:
            c=frozenset(sat.get_core() or [])
            assert c<=aa
            cores.add(c); return c
        m=set(sat.get_model())
        s=np.array([sum(bit(r,k) in m for k in range(1,K+1)) for r in range(84)])
        if not process(s): break
    return None

print("setup",round(time.monotonic()-start,1),"seconds; initial moves",len(moves),flush=True)
for p in [(26,42,42),(41,42,42),(42,42,42),(85,85,85),(69,85,85),(21,42,42),(22,42,42),(37,42,42),(38,42,42)]:
    if time.monotonic()>start+222: break
    got=[]
    for ss,secs in [((0,1,2),1.8),((1,2),5),((2,),8),((),18)]:
        c=test(pos(p)+neg(p,ss),secs)
        if c is not None: got.append((ss,len(c),sum(z<0 for z in c)))
    print("seed",p,"solved relaxations (fixed sides, core size, required zeros)",got,
          "rounds",dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)

def cost(k): return sum(1 for i in range(7) for j in range(i,7) if not k&(((1<<(j-i+1))-1)<<i))
cs=np.array([cost(k) for k in range(128)])
ids=np.arange(128**3,dtype=np.int32); a,b,c=ids&127,(ids>>7)&127,ids>>14
total=cs[a]+cs[b]+cs[c]
domain=(total<=13)&(np.maximum.reduce([cs[a],cs[b],cs[c]])<=9)
minimal=[]
for cc in sorted(cores,key=lambda c:(len(c),sorted(c))):
    if not any(z<=cc for z in minimal): minimal.append(cc)
def mapped(cc,mp):
    return [((1 if x>0 else -1)*(mp[gap.index(abs(x))]+1)) for x in cc]
def cover(ccs):
    cov=np.zeros(len(ids),dtype=bool)
    for cc in ccs:
        for mp in wallmaps:
            zz=mapped(cc,mp); p=sum(1<<(x-1) for x in zz if x>0); n=sum(1<<(-x-1) for x in zz if x<0)
            cov|=((ids&p)==p)&((ids&n)==0)
    return cov&domain
cov=cover(minimal)
print("covered ordered target masks by cost",sorted(Counter(map(int,total[cov])).items()),
      "total",int(cov.sum()),"minimal cubes",len(minimal),flush=True)

checked=[]
for k,cc in enumerate(sorted(minimal,key=lambda c:-int(cover([c]).sum()))[:3]):
    if time.monotonic()>start+267: break
    prob=cnf+[[x] for x in sorted(cc)]
    CNF(from_clauses=prob).to_file(str(work/f"cube{k}.cnf"))
    with Solver(name="g4",bootstrap_with=prob,with_proof=True) as pf:
        tm=threading.Timer(min(11,max(1,start+268-time.monotonic())),pf.interrupt); tm.start()
        try: answer=pf.solve_limited(expect_interrupt=True)
        finally: tm.cancel()
        if answer is not False: continue
        lines=[z for z in pf.get_proof() or [] if z.strip() and not z.startswith("d")]
    if not lines or lines[-1].strip()!="0": lines.append("0")
    blob=("\n".join(lines)+"\n").encode(); (work/f"cube{k}.rup").write_bytes(blob)
    good=True
    with Solver(name="m22",bootstrap_with=prob) as ck:
        for z in lines:
            lits=list(map(int,z.split())); assert lits.pop()==0
            if time.monotonic()>start+279 or ck.propagate(assumptions=[-x for x in lits])[0]:
                good=False; break
            ck.add_clause(lits)
    if good: checked.append(cc)
    print("proof signed gaps",sorted(mapped(cc,list(range(21)))),"additions",len(lines),"checked",good,
          "sha256",hashlib.sha256(blob).hexdigest(),flush=True)
CNF(from_clauses=cnf).to_file(str(work/"base.cnf"))
(work/"audit.json").write_text(json.dumps(dict(V=V,D=D.tolist(),walls=walls,wallmaps=wallmaps,
    moves=logged,pairs=pairs,balances=balances,cores=[sorted(c) for c in minimal],
    independent=[sorted(c) for c in checked],stalls=stalls),separators=(",",":")))
print("independently checked coverage",int(cover(checked).sum()),"stalls",len(stalls),
      "exactly verified moves",len(moves),"rounds",dict(stats),flush=True)
sat.delete()
```
