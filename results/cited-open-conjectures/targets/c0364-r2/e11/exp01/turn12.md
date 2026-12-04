```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from ctypes.util import find_library
from time import monotonic
import ctypes as C
import re
import numpy as np

start = monotonic()
# Move beyond the unmatched orbit. One projection now treats every eligible
# class simultaneously in which the chosen content has at most four rows.
# The 35 targets are the non-(1,1,1) rank-one Horn facets in this orientation.
V = [(i,j) for i in range(9) for j in range(i,9)]
ix = {v:k for k,v in enumerate(V)}
opp = defaultdict(list)
def edge(a,b):
    return tuple(sorted((a,b)))
def tri(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        opp[edge(u,v)].append(w)
for i in range(8):
    for j in range(i,8):
        tri((i,j),(i,j+1),(i+1,j+1))
        if i<j:
            tri((i,j),(i+1,j+1),(i+1,j))
E = sorted(e for e,ws in opp.items() if len(ws)==2)
eid = {e:i for i,e in enumerate(E)}
R = np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d = opp[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        R[k,ix[v]] += z

allowed = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L=len(word)
    i=8-L
    ans=[]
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
                    if r<2: ans.append((top,r,left,mm))
                else:
                    for dn,t,rr in allowed:
                        if rr==r: walk(s+1,left,dn,top+(t,),mm)
    for d in (0,1): walk(0,d,d,(),0)
    return ans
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
F={}
puz={}
identities=0
for I in range(1,255):
    vals=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        vals[J,K].append(s)
    for (J,K),ss in vals.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            ids=[j for j in range(84) if s>>j&1]
            assert np.array_equal(R[ids].sum(axis=0),lhs)
            identities+=1
        if len(ss)==1:
            F[I,J,K]=lhs
            puz[I,J,K]=ids
assert len(F)==8499 and identities==9011
targets=sorted(h for h in F if h[0].bit_count()==1 and h!=(1,1,1))
assert len(targets)==35

# Exact integral chart: seven lambda gaps and the row multiplicities of
# letters 1..4. Row r can contain only letters <=r. Fixed-boundary moves
# are integer circulations on the allowed row/letter bipartite graph.
cells=[(r,a) for r in range(8) for a in range(min(r+1,4))]
dim=7+len(cells)
e=np.eye(dim,dtype=int)
zero=0*e[0]
cell={c:i+7 for i,c in enumerate(cells)}
T=[[e[cell[r,a]] if (r,a) in cell else zero for a in range(4)] for r in range(8)]
lam=[sum(e[i:7],zero) for i in range(8)]
mu=[sum((t[a] for t in T),zero) for a in range(4)]+[zero]*4
nu=[l+sum(t,zero) for l,t in zip(lam,T)]
H=np.array([sum((lam[r]+sum(T[r][:i],zero) for r in range(j)),zero) for i,j in V])
S=R@H
tup=lambda a:tuple(map(int,a))
U=np.array(sorted(set(map(tup,S))-{tup(zero)}))
uid={tup(a):i for i,a in enumerate(U)}
boundary=np.array(lam+mu+nu)
Fh={h:f@H for h,f in F.items()}
for h in targets:
    assert np.array_equal(S[puz[h]].sum(axis=0),Fh[h])
gaps=[w[j]-w[j+1] for w in (lam,mu,nu) for j in range(7)]
rev=[int(f"{m:07b}"[::-1],2) for m in range(128)]
def defect(m):
    return sum(k*(k-1)//2 for k in Counter((m>>i).bit_count() for i in range(8)).values())
D=list(map(defect,range(128)))
classes=[t for t in combinations_with_replacement(range(128),3) if
         t<=tuple(sorted(rev[m] for m in t)) and sum(D[m] for m in t)<=11]
def orientations(t,L):
    return sorted({(x,y,rev[z]) for u in (t,tuple(rev[m] for m in t))
                   for x,y,z in permutations(u) if y<1<<L})
coverage={L:sum(bool(orientations(t,L)) for t in classes) for L in (3,4)}
print("Verified puzzle identities",identities,"projected rank-one targets",len(targets),
      "represented high-dimensional class orbits by content-length bound",coverage,flush=True)

lib=C.CDLL(find_library("z3"))
P,Str=C.c_void_p,C.c_char_p
def bind(n,r,*a):
    f=getattr(lib,"Z3_"+n)
    f.restype,f.argtypes=r,a
    return f
cfg=bind("mk_config",P)()
mkctx=bind("mk_context",P,P)
ctx=mkctx(cfg)
ev=bind("eval_smtlib2_string",Str,P,Str)
def smt(s,c=ctx):
    o=ev(c,s.encode()).decode().strip()
    if "(error " in o: raise RuntimeError(o[:1000])
    return o
names=[f"v{i}" for i in range(dim)]
def lin(v,ns=names):
    ts=[s if c==1 else f"(- {s})" if c==-1 else f"(* {int(c)} {s})"
        for c,s in zip(v,ns) if c]
    return "0" if not ts else ts[0] if len(ts)==1 else "(+ "+" ".join(ts)+")"
def join(op,ts):
    ts=list(ts)
    return ("true" if op=="and" else "false") if not ts else ts[0] if len(ts)==1 else "("+op+" "+" ".join(ts)+")"
def model(ns,c=ctx):
    text=smt("(get-value ("+" ".join(ns)+"))",c)
    d={k:int(s.replace("(- ","-").replace(")","")) for k,s in
       re.findall(r"\(([a-z]+\d*)\s+(\(- \d+\)|\d+)\)",text)}
    return np.array([d[k] for k in ns],dtype=int)
def ge(v,k):
    return "(assert (>= "+lin(v)+" "+str(k)+"))"
cmd=["(set-option :print-success false)"]+[f"(declare-const {n} Int)" for n in names]
cmd += [f"(define-fun s{i} () Int {lin(w)})\n(assert (>= s{i} 0))" for i,w in enumerate(U)]
cmd += [ge(w,0) for w in gaps+list(e[7:])]
cmd += [ge(n-l,1) for n,l in zip(nu,lam)]
# This is the exact sum of binomial block defects, not a bound on any
# partition part. Six bottom-mu pairs are identically equal in this chart.
eqs=[w[i]-w[j] for w in (lam,mu,nu) for i,j in combinations(range(8),2)]
nfixed=sum(not np.any(v) for v in eqs)
cmd.append("(assert ((_ at-most "+str(11-nfixed)+") "+
           " ".join("(= "+lin(v)+" 0)" for v in eqs if np.any(v))+"))")
loaded={h for h in F if h[0].bit_count() in (1,7)}
cmd += [ge(Fh[h],1) for h in sorted(loaded)]
sel={}
for i,h in enumerate(targets):
    sel[h]=f"f{i}"
    cmd.append(f"(define-fun f{i} () Bool (= {lin(Fh[h])} 1))")

# Enumerate simple bipartite cycles, including both signs, and precompute
# their exact slack losses. The cuts require only feasibility of the
# indicated translated hives; completeness of the move list is not assumed.
moves=set()
for k in (2,3,4):
    for rs0 in combinations(range(1,8),k):
        for rs1 in permutations(rs0[1:]):
            rs=(rs0[0],)+rs1
            for aa in permutations(range(4),k):
                if any((rs[i],aa[i]) not in cell or (rs[(i+1)%k],aa[i]) not in cell
                       for i in range(k)): continue
                m=np.zeros(dim,dtype=int)
                for i in range(k):
                    m[cell[rs[i],aa[i]]]+=1
                    m[cell[rs[(i+1)%k],aa[i]]]-=1
                moves.add(tup(m))
moves.update(tuple(2*v for v in m) for m in list(moves) if sum(map(abs,m))==4)
moves=sorted(moves)
M=np.array(moves,dtype=np.int16)
assert not np.any(boundary@M.T)
loss=np.maximum(0,-M@U.T).astype(np.int16)
neg=np.array([next(v for v in m if v)<0 for m in moves])
widths=np.count_nonzero(loss,axis=1)
def req(lossrow):
    return tuple((int(i),int(lossrow[i])) for i in np.flatnonzero(lossrow))
def pred(rr):
    return join("and",[f"(>= s{i} {v})" for i,v in rr])
def ban(rr):
    return "(assert (not "+pred(rr)+"))"
cuts=set()
pos=[]
for k,m in enumerate(moves):
    if np.count_nonzero(m)!=4: continue
    rr=req(loss[k])
    if neg[k]:
        if rr not in cuts: cmd.append(ban(rr));cuts.add(rr)
    else: pos.append(pred(rr))
cmd.append("(assert ((_ at-most 2) "+" ".join(pos)+"))")
smt("\n".join(cmd))
allh=list(F)
FM=np.array([Fh[h] for h in allh])
print("Integer chart dimensions",dim,"distinct slack forms",len(U),
      "fixed-boundary directions",len(moves),flush=True)

# For an uncovered integer anchor, enumerate the actual LR row arrays at
# exactly its boundary. No cap is used to infer a count of three unless
# the enumeration exhausts the full fiber.
def integer_hives(v,limit=12):
    l,mu0,n=(tup(np.array(w)@v) for w in (lam,mu,nu))
    curr=v.copy()
    pts=[]
    def row(r,used,prev):
        if r==8:
            if tuple(used)==mu0[:4]: pts.append(curr.copy())
            return
        d=n[r]-l[r]
        gg=l[r-1]-l[r] if r else d
        upper=[gg+sum(prev[:a]) for a in range(4)]
        low=[0]*4
        def letters(a,left):
            if a<0:
                if left: return
                for j in range(min(r+1,4)): curr[cell[r,j]]=low[j]
                row(r+1,[u+c for u,c in zip(used,low)],low)
                return
            if left>upper[a]: return
            hi=min(left,mu0[a]-used[a],used[a-1]-used[a] if a else left)
            for z in range(0 if a else left,hi+1):
                low[a]=z
                letters(a-1,left-z)
                if len(pts)>=limit: return
            low[a]=0
        letters(min(3,r),d)
    row(0,[0]*4,[0]*4)
    return pts

def certificate(v,pts):
    import sympy as sp
    # Look for feasible integer numerators z at a common but unknown
    # denominator d, successively outside the affine span already found.
    # This never presumes that the block-dimension proxy is correct.
    c=mkctx(cfg)
    ns=[f"z{i}" for i in range(dim)]
    scr=[f"(declare-const {s} Int)" for s in ns+["den"]]+["(assert (>= den 1))"]
    scr += [f"(assert (>= {lin(a,ns)} 0))" for a in U]
    scr += [f"(assert (= {lin(a,ns)} (* {int(a@v)} den)))" for a in boundary]
    smt("\n".join(scr),c)
    dirs=[]
    nums=[(1,v.copy())]
    for k in range(3):
        orth=(sp.Matrix([u.tolist() for u in dirs]).nullspace() if dirs else
              [sp.eye(dim)[:,i] for i in range(dim)])
        tests=[]
        for a in orth:
            den=sp.ilcm(*[t.q for t in a])
            w=np.array([int(t*den) for t in a],dtype=object)
            tests.append(f"(distinct {lin(w,ns)} (* {int(w@v)} den))")
        smt("(push)\n(assert "+join("or",tests)+")",c)
        ans=smt("(check-sat)",c)
        if ans!="sat":
            smt("(pop)",c)
            break
        val=model(ns+["den"],c)
        smt("(pop)",c)
        z,d=val[:-1],int(val[-1])
        assert min(U@z)>=0 and np.array_equal(boundary@z,d*(boundary@v))
        nums.append((d,z));dirs.append(z-d*v)
    rank=sp.Matrix([tup(H@a) for a in dirs]).rank() if dirs else 0
    print("EXACT THREE: lambda,mu,nu",*[tup(np.array(w)@v) for w in (lam,mu,nu)],
          "three base hives",[tup(H@pt) for pt in pts],
          "rational hives (den,num)",[(dd,tup(H@z)) for dd,z in nums],
          "certified affine rank",rank,flush=True)
    return rank>=3

stats=Counter()
def refine(v):
    assert min(U@v)>=0
    bad=np.flatnonzero(FM@v<1)
    if len(bad):
        add={allh[k] for k in bad}-loaded
        assert add
        loaded.update(add)
        smt("\n".join(ge(Fh[h],1) for h in sorted(add)))
        stats["strictness refinements"]+=1
        return False
    ok=np.flatnonzero(np.all(loss<=U@v,axis=1))
    nn=sorted((k for k in ok if neg[k]),key=lambda k:(widths[k],k))[:24]
    pp=sorted((k for k in ok if not neg[k]),key=lambda k:(widths[k],k))[:10]
    cand={req(loss[k]) for k in nn}
    cand.update(sorted({req(np.maximum.reduce(loss[list(ids)])) for ids in combinations(pp,3)},
                       key=lambda r:(len(r),r))[:15])
    if not cand:
        pts=integer_hives(v)
        assert pts and all(min(U@pt)>=0 and np.array_equal(boundary@v,boundary@pt) for pt in pts)
        if len(pts)<=3:
            if len(pts)==3 and certificate(v,pts): return True
            if len(pts)==3:
                raise RuntimeError("Three-hive boundary found; affine-rank test insufficient for exclusion")
            smt("(assert (not "+join("and",[f"(= {lin(a)} {int(a@v)})" for a in boundary])+"))")
            stats["exact smaller fibers blocked"]+=1
            return False
        ms=[pt-v for pt in pts if np.any(pt!=v)]
        assert all(not np.any(boundary@m) for m in ms)
        cand={req(np.maximum(0,-U@m)) for m in ms if next(z for z in m if z)<0}
        if not cand:
            cand={req(np.maximum.reduce([np.maximum(0,-U@m) for m in t]))
                  for t in combinations(ms[:7],3)}
    fresh=cand-cuts
    assert fresh
    cuts.update(fresh)
    smt("\n".join(ban(rr) for rr in sorted(fresh)))
    stats["valid move refinements"]+=1
    return False

# Try broad four-letter projections first; split hard unions, and retain
# the three-letter subdomain as a fallback. Only definite UNSAT closes a
# projection. Every actual margin-one anchor is in exactly one defect slice.
done={3:set(),4:set()}
deferrals=[]
queue=deque([(4,targets)])
found=False
while queue and monotonic()-start<246 and not found:
    L,group=queue.popleft()
    group=[h for h in group if h not in done[L]]
    if not group: continue
    t0=monotonic()
    while monotonic()-start<249:
        extra="(assert (= "+lin(mu[3])+" 0))" if L==3 else ""
        ms=1400 if len(group)>1 else 2600
        smt(f"(set-option :timeout {ms})\n(push)\n"+extra+"\n(assert "+
            join("or",[sel[h] for h in group])+")")
        ans=smt("(check-sat)")
        if ans=="sat": v=model(names)
        smt("(pop)")
        if ans=="unsat":
            done[L].update(group)
            if L==4: done[3].update(group)
            print("Exact empty: content rows <=",L,"masks",group,flush=True)
            break
        if ans=="sat":
            assert any(Fh[h]@v==1 for h in group)
            found=refine(v)
            if found: break
            if monotonic()-t0<6: continue
        if len(group)>1:
            k=len(group)//2
            queue.extend([(L,group[:k]),(L,group[k:])])
            if L==4 and len(group)==35: queue.appendleft((3,group))
        else:
            deferrals.append((L,group[0]))
        break
print("Exactly excluded physical facets by content-length domain:",
      {L:len(done[L]) for L in done},"of 35 each; chart covers",coverage,
      "orbits in at least one orientation, not all facets of those orbits.")
print("Unresolved four-letter masks:",[h for h in targets if h not in done[4]])
print("Refinements",dict(stats),"strict forms loaded",len(loaded),
      "verified move cuts",len(cuts),"elapsed",round(monotonic()-start,2))
```
