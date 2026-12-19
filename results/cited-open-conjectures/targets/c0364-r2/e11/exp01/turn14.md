```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import product, combinations, combinations_with_replacement
from ctypes.util import find_library
from time import monotonic
import ctypes as C
import re
import numpy as np

start = monotonic()
# Next 35 matched classes: mu=(a,b,b,b,0,0,0,0), a>b>0.
# Use integer heights on components of forced equal-slope edges, rather
# than a chart specific to a particular number of tableau letters.
n = 8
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
        if i<j: tri((i,j),(i+1,j+1),(i+1,j))
E = sorted(e for e,ws in opp.items() if len(ws)==2)
eid = {e:i for i,e in enumerate(E)}
R = np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d = opp[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        R[k,ix[v]] += z
tup = lambda a: tuple(map(int,a))
Rset = set(map(tup,R))
allowed = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L=len(word); i=8-L; out=[]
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
A0,B0,C0=(0,0),(0,8),(8,8)
sides=((A0,B0,C0),(B0,C0,A0),(A0,C0,B0))
def node(side,depth,j):
    a,b,c=side
    return tuple(a[k]+(b[k]-a[k])*j//8+(c[k]-a[k])*depth//8 for k in range(2))
eye45=np.eye(45,dtype=int)
def slope(side,l,j):
    return eye45[ix[node(side,l,j+1)]]-eye45[ix[node(side,l,j)]]
# Check the actual rhombi giving interlacing of each inward edge. Equal
# slopes on a boundary block force its whole inward triangular array.
for side in sides:
    for l in range(1,8):
        for j in range(8-l):
            s=slope(side,l,j)
            assert tup(slope(side,l-1,j)-s) in Rset
            assert tup(s-slope(side,l-1,j+1)) in Rset
B=np.zeros((3,256,45),dtype=int)
for a,side in enumerate(sides):
    for m in range(1,256):
        b=m&-m
        B[a,m]=B[a,m^b]+slope(side,0,b.bit_length()-1)
hlist=[]; forms=[]; puzzlesl=[]; integers=0
for I in range(1,255):
    vals=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        vals[J,K].append(s)
    for (J,K),ss in sorted(vals.items()):
        f=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            ids=[j for j in range(84) if s>>j&1]
            assert np.array_equal(R[ids].sum(axis=0),f)
            integers+=1
        if len(ss)==1:
            hlist.append((I,J,K));forms.append(f);puzzlesl.append(ids)
assert len(hlist)==8499 and integers==9011
forms=np.array(forms)
def cg(m,t):
    return 8*(m&((1<<t)-1)).bit_count()-t*m.bit_count()
GF=np.array([[z*cg(m,j) for m,z in zip(h,(1,1,-1)) for j in range(1,8)] for h in hlist])
# Precompute componentwise domination bitsets in the actual orientation.
le={}
for i,col in enumerate(GF.T):
    for z in np.unique(col):
        le[i,int(z)]=int.from_bytes(np.packbits(col<=z,bitorder="little").tobytes(),"little")

def defect(m):
    return sum(k*(k-1)//2 for k in Counter((m>>i).bit_count() for i in range(8)).values())
rev=lambda m:int(f"{m:07b}"[::-1],2)
def canon(t):
    x,y,z=t
    u=(x,y,rev(z))
    return min(tuple(sorted(u)),tuple(sorted(rev(k) for k in u)))
classes={}
for x,z in product(range(128),repeat=2):
    if defect(x)+defect(z)==2:
        t=(x,9,z)
        classes.setdefault(canon(t),t)
cases=list(sorted(classes.values(),key=lambda t:(-t[2],-t[0])))[:35]
assert len(cases)==35 and all(21-sum(map(defect,t))==10 for t in cases)
print("Actual puzzle identities",integers,"verified interlacing on three sides;",
      "distinct four-letter target orbits",len(classes),"scheduled",len(cases),flush=True)

def chart(t):
    active=[7*s+i for s,m in enumerate(t) for i in range(7) if m>>i&1]
    # Eliminate mu1-mu2, whose coefficient in the trace is +1.
    nb=len(active); e=np.eye(nb,dtype=int); zero=0*e[0]
    g=[zero.copy() for _ in range(21)]
    for j,i in enumerate(a for a in active if a!=7):g[i]=e[j]
    g[7]=8*e[-1]-sum(((1 if i<14 else -1)*(i%7+1)*g[i] for i in active if i!=7),zero)
    w=[[sum(g[7*s+i:7*s+7],zero)+(e[-1] if s==2 else zero) for i in range(8)] for s in range(3)]
    assert np.array_equal(sum(w[0]+w[1],zero),sum(w[2],zero))
    adj=[[] for _ in range(46)]
    def link(u,v,d):
        adj[u].append((v,d));adj[v].append((u,-d))
    for k,side in enumerate(sides):
        base=sum(w[0],zero) if k==1 else zero
        for j in range(9):
            link(45,ix[node(side,0,j)],base+sum(w[k][:j],zero))
        ends=[0]+[j+1 for j in range(7) if t[k]>>j&1]+[8]
        for lo,hi in zip(ends,ends[1:]):
            for depth in range(1,hi-lo):
                for j in range(lo,hi-depth):
                    link(ix[node(side,depth,j)],ix[node(side,depth,j+1)],w[k][lo])
    labels={}; offset={}; comp=-1
    for root in [45]+list(range(45)):
        if root in labels:continue
        labels[root]=comp;offset[root]=zero; todo=[root]
        while todo:
            u=todo.pop()
            for v,d in adj[u]:
                vv=offset[u]+d
                if v in labels:
                    assert labels[v]==comp and np.array_equal(offset[v],vv)
                else:
                    labels[v]=comp;offset[v]=vv;todo.append(v)
        comp+=1
    H=np.zeros((45,nb+comp),dtype=int)
    for i in range(45):
        H[i,:nb]=offset[i]
        if labels[i]>=0:H[i,nb+labels[i]]=1
    assert comp==10
    gap=np.array([g[i] for i in active])
    assert np.array_equal(8*(forms@H)[:,:nb],GF[:,active]@gap)
    assert not np.any((forms@H)[:,nb:])
    return nb,active,gap,np.array(w),H

lib=C.CDLL(find_library("z3")); P=C.c_void_p; Str=C.c_char_p
def bind(n,r,*a):
    f=getattr(lib,"Z3_"+n); f.restype,f.argtypes=r,a
    return f
cfg=bind("mk_config",P)()
mkctx=bind("mk_context",P,P);free=bind("del_context",None,P)
ev=bind("eval_smtlib2_string",Str,P,Str)
def cmd(ctx,s):
    o=ev(ctx,s.encode()).decode().strip()
    if "(error " in o:raise RuntimeError(o[:1000])
    return o
def join(op,ts):
    ts=list(ts)
    return ("true" if op=="and" else "false") if not ts else ts[0] if len(ts)==1 else "("+op+" "+" ".join(ts)+")"
def lin(r,names):
    ts=[s if a==1 else f"(- {s})" if a==-1 else f"(* {int(a)} {s})" for a,s in zip(r,names) if a]
    return "0" if not ts else ts[0] if len(ts)==1 else "(+ "+" ".join(ts)+")"
def model(ctx,names):
    s=cmd(ctx,"(get-value ("+" ".join(names)+"))")
    vals={k:int(a.replace("(- ","-").replace(")","")) for k,a in
          re.findall(r"\(([a-z]+\d*)\s+(\(- \d+\)|\d+)\)",s)}
    return np.array([vals[n] for n in names],dtype=int)
allmoves=np.array([m for m in product((-1,0,1),repeat=10) if any(m)],dtype=np.int16)
neg=np.array([next(int(v) for v in m if v)<0 for m in allmoves])
smallmoves=np.flatnonzero(np.count_nonzero(allmoves,axis=1)<=2)
def req(row):
    return tuple((int(i),int(row[i])) for i in np.flatnonzero(row))
def pred(rr):
    return join("and",[f"(>= s{i} {v})" for i,v in rr])
def ban(rr):
    return "(assert (not "+pred(rr)+"))"

def project(t,deadline):
    nb,active,gap,w,H=chart(t)
    S=R@H
    U=np.array(sorted(set(map(tup,S))-{(0,)*H.shape[1]}))
    uid={tup(a):i for i,a in enumerate(U)}
    ixr=[uid.get(tup(a),-1) for a in S]
    supports=[tuple(sorted(ixr[j] for j in ids if ixr[j]>=0)) for ids in puzzlesl]
    # On a strictly positive support, a strictly dominated margin cannot
    # be one. Keep one actual puzzle for each equal restricted form.
    ids=sorted(range(len(hlist)),key=lambda i:(len(supports[i]),hlist[i]))
    vals={}
    for i in ids:vals.setdefault(tup(GF[i,active]),i)
    mins=[]; bit=0
    for v,i in sorted(vals.items(),key=lambda p:(sum(p[0]),p[0])):
        cand=bit
        for a,z in zip(active,v):
            if not cand:break
            cand &= le[a,z]
        if cand:continue
        bit |= 1<<i;mins.append(i)
    strict=[]
    for a in sorted(set(frozenset(supports[i]) for i in mins),key=lambda a:(len(a),tuple(sorted(a)))):
        if not any(b<=a for b in strict):strict.append(a)
    c=mkctx(cfg); ns=[f"v{i}" for i in range(H.shape[1])]
    script=["(set-option :print-success false)"]+[f"(declare-const {s} Int)" for s in ns]
    script += [f"(define-fun s{i} () Int {lin(r,ns)})\n(assert (>= s{i} 0))" for i,r in enumerate(U)]
    script += [f"(assert (>= {lin(r,ns[:nb])} 1))" for r in gap]
    script += ["(assert "+join("or",[f"(>= s{i} 1)" for i in sorted(a)])+")" for a in strict]
    # Nonnegative integral puzzle terms and the strict clauses are already
    # known. The following cap at ONE is exact, including repeated terms.
    for j,i in enumerate(mins):
        counts=Counter(supports[i])
        cond=[f"(< s{k} {2 if m==1 else 1})" for k,m in counts.items()]
        singles=[f"(>= s{k} 1)" for k,m in counts.items() if m==1]
        if len(singles)>1:cond+=["((_ at-most 1) "+" ".join(singles)+")"]
        script.append(f"(define-fun f{j} () Bool {join('and',cond)})")
    loss=np.maximum(0,-allmoves@U[:,nb:].T).astype(np.int8)
    width=np.count_nonzero(loss,axis=1)
    cuts=set();pos=[]
    for k in smallmoves:
        r=req(loss[k])
        if neg[k]:
            if r not in cuts:script.append(ban(r));cuts.add(r)
        else:pos.append(pred(r))
    script.append("(assert ((_ at-most 2) "+" ".join(pos)+"))")
    cmd(c,"\n".join(script))
    group=list(range(len(mins)));todo=deque([group]); solved=[];refs=0
    def fixed_fiber(v):
        # Independent exact projection at the designated boundary. No
        # heuristic displacement is used to infer a small count.
        cc=mkctx(cfg); qn=[f"z{i}" for i in range(10)]
        cmd(cc,"\n".join([f"(declare-const {s} Int)" for s in qn]+
            [f"(assert (>= {lin(r[nb:],qn)} {int(-r[:nb]@v[:nb])}))" for r in U]))
        pts=[]
        while len(pts)<8:
            ans=cmd(cc,"(check-sat)")
            if ans=="unsat":break
            assert ans=="sat"
            z=model(cc,qn);pts.append(z)
            cmd(cc,"(assert "+join("or",[f"(distinct {s} {v})" for s,v in zip(qn,z)])+")")
        free(cc)
        return pts
    def certificate(v,pts):
        import sympy as sp
        cc=mkctx(cfg);zz=[f"z{i}" for i in range(10)]
        cmd(cc,"\n".join([f"(declare-const {s} Int)" for s in zz+["den"]]+["(assert (>= den 1))"]+
           [f"(assert (>= (+ {lin(r[nb:],zz)} (* {int(r@v)} den)) 0))" for r in U]))
        dirs=[];nums=[(1,tup(H@v))]
        for k in range(3):
            orth=sp.Matrix(dirs).nullspace() if dirs else sp.eye(10).columnspace()
            normals=[]
            for a in orth:
                mult=sp.ilcm(*[b.q for b in a])
                normals.append([int(b*mult) for b in a])
            cmd(cc,"(push)\n(assert "+join("or",[f"(distinct {lin(r,zz)} 0)" for r in normals])+")")
            ans=cmd(cc,"(check-sat)")
            if ans!="sat":cmd(cc,"(pop)");break
            val=model(cc,zz+["den"]);cmd(cc,"(pop)")
            z,den=val[:-1],int(val[-1]); num=den*v.copy();num[nb:]+=z
            assert min(U@num)>=0
            dirs.append(tup(z));nums.append((den,tup(H@num)))
        free(cc)
        print("EXACT THREE",t,"partitions",[tup(a@v[:nb]) for a in w],
              "base hives",[tup(H@np.r_[v[:nb],z]) for z in pts],
              "rational hives (den,num)",nums,
              "affine rank",sp.Matrix([tup(H[:,nb:]@a) for a in dirs]).rank(),flush=True)
    found=False
    while todo and monotonic()<deadline:
        gg=todo.popleft()
        cmd(c,"(set-option :timeout 1600)\n(push)\n(assert "+join("or",[f"f{j}" for j in gg])+")")
        ans=cmd(c,"(check-sat)")
        if ans=="sat":v=model(c,ns)
        cmd(c,"(pop)")
        if ans=="unsat":
            solved+=gg;continue
        if ans!="sat":
            if len(gg)>1:
                k=len(gg)//2;todo.extend((gg[:k],gg[k:]))
            continue
        margins=forms@(H@v)
        assert min(margins)>=1 and min(margins[mins[j]] for j in gg)==1 and min(U@v)>=0
        ok=np.flatnonzero(np.all(loss<=U@v,axis=1))
        nn=sorted((k for k in ok if neg[k]),key=lambda k:(width[k],k))[:24]
        pp=sorted((k for k in ok if not neg[k]),key=lambda k:(width[k],k))[:9]
        cand={req(loss[k]) for k in nn}
        cand.update(sorted({req(np.maximum.reduce(loss[list(cc)])) for cc in combinations(pp,3)},
                           key=lambda r:(len(r),r))[:15])
        if not cand:
            pts=fixed_fiber(v)
            assert pts and all(min(U@np.r_[v[:nb],z])>=0 for z in pts)
            if len(pts)==3:
                certificate(v,pts);found=True;break
            if len(pts)<3:
                cmd(c,"(assert "+join("or",[f"(distinct {s} {z})" for s,z in zip(ns[:nb],v[:nb])])+")")
                todo.appendleft(gg);continue
            mm=[z-v[nb:] for z in pts if any(z!=v[nb:])]
            cand={req(np.maximum(0,-U[:,nb:]@m)) for m in mm if next(z for z in m if z)<0}
            if not cand:
                cand={req(np.maximum.reduce([np.maximum(0,-U[:,nb:]@m) for m in cc]))
                      for cc in combinations(mm[:7],3)}
        fresh=cand-cuts
        assert fresh
        cmd(c,"\n".join(ban(r) for r in sorted(fresh)));cuts.update(fresh);refs+=1
        todo.appendleft(gg)
    free(c)
    print("Physical masks",t,"invariant key",canon(t),"projections empty",len(solved),
          "of",len(mins),"model refinements",refs,"elapsed",round(monotonic()-start,1),flush=True)
    if 0<len(solved)<len(mins):
        print("Exact partial mask-set bitvector in (sum gapform, gapform) order",
              hex(sum(1<<j for j in solved)),flush=True)
    return len(solved),len(mins),found

results=[]
for j,t in enumerate(cases):
    left=251-(monotonic()-start)
    if left<2:break
    a,b,hit=project(t,monotonic()+left/(len(cases)-j))
    results.append((t,a,b))
    if hit:break
print("Four-letter class orbits completed",[canon(t) for t,a,b in results if a==b],
      "partial or unattempted",len(cases)-sum(a==b for t,a,b in results),
      "exact empty minimal-margin projections",sum(a for t,a,b in results))
```
