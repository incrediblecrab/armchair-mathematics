```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import product, combinations
from ctypes.util import find_library
from time import monotonic
import ctypes as C
import re
import numpy as np

start = monotonic()
V = [(i,j) for i in range(9) for j in range(i,9)]
ix = {v:k for k,v in enumerate(V)}
op = defaultdict(list)
def edge(a,b):
    return tuple(sorted((a,b)))
def tri(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        op[edge(u,v)].append(w)
for i in range(8):
    for j in range(i,8):
        tri((i,j),(i,j+1),(i+1,j+1))
        if i<j:
            tri((i,j),(i+1,j+1),(i+1,j))
E = sorted(e for e,ws in op.items() if len(ws)==2)
eid = {e:i for i,e in enumerate(E)}
R = np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d = op[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        R[k,ix[v]] += z

# Unmatched orbit: the 26 integral chart coordinates from run 9.
e = np.eye(26,dtype=int)
zero = 0*e[0]
ds,g = list(e[:8]),list(e[8:15])
x = [zero]+list(e[15:21])+[zero]
q = sum(x,zero)
y = [zero,zero]+list(e[21:26])+[q-sum(e[21:26],zero)]
p = sum(ds,zero)-3*q
lam = [sum(g[i:],zero) for i in range(8)]
mu = [p+q,q,q]+[zero]*5
nu = [a+b for a,b in zip(lam,ds)]
rows = [(d-b-c,b,c) for d,b,c in zip(ds,x,y)]
H = np.array([sum((lam[t]+sum(rows[t][:i],zero) for t in range(j)),zero)
              for i,j in V])
D = np.zeros((26,10),dtype=int)
D[15:20,:5] = np.eye(5,dtype=int)
D[20,:5] = -1
D[21:,5:] = np.eye(5,dtype=int)
assert not np.any(np.array(lam+mu+nu)@D)
tup = lambda a: tuple(map(int,a))
S = R@H
U = np.array(sorted(set(map(tup,S))-{tup(zero)}))
uid = {tup(a):i for i,a in enumerate(U)}
N = U@D
allowed = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L=len(word)
    i=8-L
    out=[]
    def walk(s,left,d,top,m):
        j=i+s
        a,b,c=(i,j),(i,j+1),(i+1,j+1)
        for bot,r,dl in allowed:
            if bot!=word[s] or dl!=d: continue
            mm=m
            for z,u,v in ((bot,a,b),(r,b,c),(d,a,c)):
                if z==2:
                    if edge(u,v) not in eid: break
                    mm|=1<<eid[edge(u,v)]
            else:
                if s==L-1:
                    if r<2: out.append((top,r,left,mm))
                else:
                    for dn,t,rr in allowed:
                        if rr==r: walk(s+1,left,dn,top+(t,),mm)
    for d in (0,1): walk(0,d,d,(),0)
    return out
@cache
def puzzles(word):
    if not word: return [(0,0,0)]
    return [((J<<1)|r,(K<<1)|d,m|ss) for top,r,d,m in strips(word)
            for J,K,ss in puzzles(top)]
B=np.zeros((3,256,45),dtype=int)
for o,path in enumerate(([(0,i) for i in range(9)],[(i,8) for i in range(9)],
                         [(i,i) for i in range(9)])):
    for m in range(1,256):
        b=m&-m
        t=b.bit_length()-1
        B[o,m]=B[o,m^b]
        B[o,m,ix[path[t+1]]]+=1
        B[o,m,ix[path[t]]]-=1
def cg(m,t):
    return 8*(m&((1<<t)-1)).bit_count()-t*m.bit_count()
G=defaultdict(list)
mask={}
forms={}
total=0
for I in range(1,255):
    sols=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        sols[J,K].append(s)
    for (J,K),ss in sols.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            ids=[j for j in range(84) if s>>j&1]
            assert np.array_equal(R[ids].sum(axis=0),lhs)
            total+=1
        if len(ss)==1:
            h=(I,J,K)
            mask[h]=tuple(sorted(uid[tup(S[j])] for j in ids if np.any(S[j])))
            forms[h]=lhs@H
            v=tuple(cg(I,t) for t in range(1,8))+tuple(cg(J,t) for t in (1,3))+tuple(-cg(K,t) for t in range(1,8))
            G[v].append(h)
small=[]
A=np.empty((len(G),16),dtype=int)
for v in sorted(G,key=lambda v:(sum(v),v)):
    if small and np.any(np.all(A[:len(small)]<=v,axis=1)): continue
    A[len(small)]=v
    h=min(G[v],key=lambda h:(len(mask[h]),h))
    assert np.array_equal(U[list(mask[h])].sum(axis=0),forms[h])
    small.append(h)
assert total==9011 and len(mask)==8499 and len(small)==1161

lib=C.CDLL(find_library("z3"))
P,T=C.c_void_p,C.c_char_p
def bind(name,r,*args):
    f=getattr(lib,"Z3_"+name)
    f.restype,f.argtypes=r,args
    return f
cfg=bind("mk_config",P)()
mkctx=bind("mk_context",P,P)
ctx=mkctx(cfg)
ev=bind("eval_smtlib2_string",T,P,T)
def smt(cmd,c=None):
    out=ev(ctx if c is None else c,cmd.encode()).decode().strip()
    if "(error " in out: raise RuntimeError(out[:1200])
    return out
names=[f"v{i}" for i in range(26)]
def lin(v,ns=names):
    ts=[s if a==1 else f"(- {s})" if a==-1 else f"(* {int(a)} {s})"
        for a,s in zip(v,ns) if a]
    return "0" if not ts else ts[0] if len(ts)==1 else "(+ "+" ".join(ts)+")"
def join(op,ts):
    ts=list(ts)
    return ("true" if op=="and" else "false") if not ts else ts[0] if len(ts)==1 else "("+op+" "+" ".join(ts)+")"
cmd=["(set-option :print-success false)"]
cmd += [f"(declare-const {s} Int)" for s in names]
cmd += [f"(define-fun s{i} () Int {lin(v)})\n(assert (>= s{i} 0))"
        for i,v in enumerate(U)]
cmd += [f"(assert (>= {lin(v)} 1))" for v in g+ds+[p,q]+[nu[i]-nu[i+1] for i in range(7)]]
def threshold(i,k):
    return f"(>= s{i} {k})"
# All strict margins, encoded using their actual puzzle terms. If one
# support contains another, the smaller positive clause implies the larger.
sets=[]
for a in sorted(set(frozenset(v) for v in mask.values()),key=lambda a:(len(a),tuple(sorted(a)))):
    if not any(b<=a for b in sets): sets.append(a)
assert sets and min(map(len,sets))>0
for a in sets:
    cmd.append("(assert "+join("or",[threshold(i,1) for i in sorted(a)])+")")

# A target selector is exact on this domain. Repeated forms are not
# collapsed to coefficient one. This describes the union of defect slices.
targets={}
for t,h in enumerate(small):
    mult=Counter(mask[h])
    terms=[f"(not {threshold(i,1 if m>1 else 2)})" for i,m in mult.items()]
    singles=[threshold(i,1) for i,m in mult.items() if m==1]
    if len(singles)>1: terms.append("((_ at-most 1) "+" ".join(singles)+")")
    targets[h]=f"f{t}"
    cmd.append(f"(define-fun f{t} () Bool {join('and',terms)})")

def req(m):
    return tuple((i,-int(v)) for i,v in enumerate(N@np.asarray(m)) if v<0)
def combine(rs):
    c={}
    for r in rs:
        for i,k in r: c[i]=max(k,c.get(i,0))
    return tuple(sorted(c.items()))
def forbidden(r):
    return "(assert (not "+join("and",[threshold(i,k) for i,k in r])+"))"
ar=[a for a in product((-1,0,1),repeat=6) if sum(a)==0]
dirs=sorted({a[:5]+b[:5] for a,b in product(ar,repeat=2) if any(a+b)})
base={a[:5]+b[:5] for a,b in product(ar,repeat=2)
      if any(a+b) and sum(map(abs,a))<=2 and sum(map(abs,b))<=2}
base.update(tuple(2*v for v in m) for m in list(base) if not any(m[:5]) or not any(m[5:]))
cutset=set()
pos=[]
for m in sorted(base):
    r=req(m)
    if next(v for v in m if v)<0:
        if r not in cutset: cmd.append(forbidden(r));cutset.add(r)
    else:
        pos.append(join("and",[threshold(i,k) for i,k in r]))
cmd.append("(assert ((_ at-most 2) "+" ".join(pos)+"))")
smt("\n".join(cmd))
moves=np.array(dirs,dtype=np.int16)
loss=np.maximum(0,-moves@N.T).astype(np.int16)
neg=np.array([next(z for z in m if z)<0 for m in dirs])
sizes=(loss!=0).sum(axis=1)
print("Actual identities",total,"unmatched margins",len(small),"minimal strict puzzle clauses",len(sets),
      "seed displacements",len(base),"additional model separators",len(dirs),flush=True)

# If the finite list has no separator, enumerate actual integer hives
# until a fourth appears or the entire fiber is exhausted.
def enumerate_hives(v,limit):
    d=tup(v[:8]); gaps=tup(v[8:15]); Q=int(q@v); m1=int((p+q)@v)
    out=[]
    def rec(r,c1,c2,c3,A,B,X,Y):
        if r==8:
            if (c1,c2,c3)==(m1,Q,Q):
                assert X[0]==X[7]==Y[0]==Y[1]==0
                out.append(tup(v[:15])+tuple(X[1:7])+tuple(Y[2:7]))
            return
        a=d[r]; gg=gaps[r-1] if r else sum(d)
        if a>gg+A+B:return
        for z in range(max(0,a-gg-A),min(Q-c3,c2-c3,a)+1):
            for b in range(max(0,a-z-gg,a-z-(m1-c1)),min(a-z,Q-c2,c1-c2)+1):
                u=a-z-b
                rec(r+1,c1+u,c2+b,c3+z,u,b,X+[b],Y+[z])
                if len(out)>=limit:return
    rec(0,0,0,0,0,0,[],[])
    return out

def model(s,ns):
    vals={a:int(b.replace("(- ","-").replace(")",""))
          for a,b in re.findall(r"\(([a-z]+\d*)\s+(\(- \d+\)|\d+)\)",s)}
    return np.array([vals[n] for n in ns],dtype=int)
def certificate(v,pts):
    # Find an integral numerator for a rational relative-interior hive
    # at this precise boundary; give four independent perturbations.
    c=mkctx(cfg)
    ns=["u"+str(i) for i in range(10)]+["den"]
    A=np.column_stack((N,U@v))
    margin=1+int(np.abs(N[:,:3]).max())
    script=[f"(declare-const {s} Int)" for s in ns]+["(assert (>= den 1))"]
    script += [f"(assert (>= {lin(a,ns)} {margin}))" for a in A]
    assert smt("\n".join(script)+"\n(check-sat)",c)=="sat"
    val=model(smt("(get-value ("+" ".join(ns)+"))",c),ns)
    den=int(val[-1])
    z=den*v+D@val[:-1]
    nums=[z]+[z+D[:,i] for i in range(3)]
    assert all(min(U@w)>=0 for w in nums)
    import sympy as sp
    assert sp.Matrix(np.array([H@(w-z) for w in nums[1:]]).tolist()).rank()==3
    print("CERTIFIED TRIPLE lambda,mu,nu",*[tup(np.array(ws)@v) for ws in (lam,mu,nu)])
    print("Complete base hives in lex (i,j), 0<=i<=j<=8:",[tup(H@a) for a in pts])
    print("Four affinely independent rational hives, denominator",den,
          "numerators",[tup(H@w) for w in nums],flush=True)

def separate(v):
    assert np.min(U@v)>=0
    feasible=np.all(loss<=U@v,axis=1)
    ids=np.flatnonzero(feasible)
    negative=sorted((i for i in ids if neg[i]),key=lambda i:(sizes[i],i))
    positive=sorted((i for i in ids if not neg[i]),key=lambda i:(sizes[i],i))
    cuts=set(req(dirs[i]) for i in negative[:20])
    if len(positive)>=3:
        rs=[req(dirs[i]) for i in positive[:10]]
        triples=sorted({combine(t) for t in combinations(rs,3)},key=lambda t:(len(t),t))
        cuts.update(triples[:12])
    if not cuts:
        pts=enumerate_hives(v,16)
        assert all(min(U@np.asarray(a))>=0 for a in pts)
        if len(pts)<4:
            print("Exhaustive integer fiber size",len(pts),"chart",tup(v),flush=True)
            if len(pts)==3: certificate(v,pts)
            return len(pts)
        ms=[]
        for a in pts:
            w=np.asarray(a)-v
            if np.any(w):
                m=tup(w[15:20])+tup(w[21:])
                assert np.array_equal(D@np.asarray(m),w)
                ms.append(m)
        cuts={req(m) for m in ms if next(x for x in m if x)<0}
        if not cuts:
            cuts={combine(t) for t in combinations([req(m) for m in ms[:7]],3)}
    fresh=cuts-cutset
    assert fresh
    cutset.update(fresh)
    smt("\n".join(forbidden(r) for r in sorted(fresh)))
    return None

# First try the union of all physical tests. On timeout, partition into 35
# contiguous batches, then bisect difficult ones. Every UNSAT is a complete
# exact exclusion for its full batch, not a count of unsuccessful samples.
ordered=sorted(small,key=lambda h:(h[0].bit_count(),h))
groups=[ordered[i*len(ordered)//35:(i+1)*len(ordered)//35] for i in range(35)]
todo=deque([ordered])
cleared=set()
unresolved=set()
stats=Counter()
stop=False
while todo and monotonic()-start<246 and not stop:
    group=todo.popleft()
    whole=len(group)==len(small)
    ms=1700 if whole else 1300 if len(group)>1 else 2400
    refinements=0
    t0=monotonic()
    while monotonic()-start<249:
        smt(f"(set-option :timeout {ms})\n(push)\n(assert "+join("or",[targets[h] for h in group])+")")
        ans=smt("(check-sat)")
        if ans=="sat":
            v=model(smt("(get-value ("+" ".join(names)+"))"),names)
        smt("(pop)")
        if ans=="unsat":
            cleared.update(group)
            stats["UNSAT groups"]+=1
            break
        if ans=="sat":
            assert any(forms[h]@v==1 for h in group)
            assert all(forms[h]@v>=1 for h in small)
            found=separate(v)
            refinements+=1
            stats["exact model refinements"]+=1
            if found is not None:
                stop=True
                break
            if monotonic()-t0<(12 if whole else 6):continue
        if whole:
            todo.extend(groups)
        elif len(group)>1:
            k=len(group)//2
            todo.extend((group[:k],group[k:]))
        else:
            unresolved.update(group)
        stats["split or deferred"]+=1
        break
    if whole or len(cleared)//100>(len(cleared)-len(group))//100 and ans=="unsat":
        print("After group size",len(group),"exactly cleared",len(cleared),
              "refinements",stats["exact model refinements"],"seconds",round(monotonic()-start,1),flush=True)
print("Unmatched orbit, all sizes: exact empty joint projections by subset rank",
      sorted(Counter(h[0].bit_count() for h in cleared).items()),
      "total",len(cleared),"of",len(small))
remaining=[h for h in ordered if h not in cleared]
print("Unresolved (never exclusions):",remaining if len(remaining)<=80 else (len(remaining),remaining[:30]))
print("Solver outcomes",dict(stats),"verified exclusion cuts",len(cutset),"seconds",round(monotonic()-start,2))
```
