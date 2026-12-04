```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product, combinations
from ctypes.util import find_library
from time import monotonic
import ctypes as C
import re
import numpy as np
import sympy as sp

start = monotonic()
# The ten high-dimensional orbits admitting a three-letter orientation have
# bottom content block length five, costing ten of the eleven allowed equal
# pairs. Thus at most one further pair can be equal. Start with the matched
# orbits immediately adjacent to the previously settled unmatched orbit.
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
        if i<j: tri((i,j),(i+1,j+1),(i+1,j))
E = sorted(e for e,ws in op.items() if len(ws)==2)
eid = {e:i for i,e in enumerate(E)}
R=np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d=op[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        R[k,ix[v]]+=z
allowed=((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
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
B=np.zeros((3,256,45),dtype=int)
for z,path in enumerate(([(0,i) for i in range(9)],[(i,8) for i in range(9)],
                         [(i,i) for i in range(9)])):
    for m in range(1,256):
        b=m&-m; k=b.bit_length()-1
        B[z,m]=B[z,m^b]
        B[z,m,ix[path[k+1]]]+=1
        B[z,m,ix[path[k]]]-=1
F={}; masks={}; total=0
for I in range(1,255):
    vv=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        vv[J,K].append(s)
    for (J,K),ss in vv.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            ids=[j for j in range(84) if s>>j&1]
            assert np.array_equal(R[ids].sum(axis=0),lhs)
            total+=1
        if len(ss)==1: F[I,J,K]=lhs; masks[I,J,K]=ids
assert len(F)==8499 and total==9011

tup=lambda a:tuple(map(int,a))
# Original chart: row differences, lambda gaps, counts of twos in rows 2..8,
# counts of threes in rows 3..8. Row sums fix the remaining ones.
dim=28
e=np.eye(dim,dtype=int); zero=0*e[0]
ds=list(e[:8]); gs=list(e[8:15])
x=[zero]+list(e[15:22]); y=[zero,zero]+list(e[22:])
T=[(d-b-c,b,c) for d,b,c in zip(ds,x,y)]
lam=[sum(gs[i:],zero) for i in range(8)]
mu=[sum((t[a] for t in T),zero) for a in range(3)]+[zero]*5
nu=[l+d for l,d in zip(lam,ds)]
H=np.array([sum((lam[r]+sum(T[r][:i],zero) for r in range(j)),zero)
            for i,j in V])
S=R@H
bd=np.array(lam+mu+nu)
gaps=np.array([w[i]-w[i+1] for w in (lam,mu,nu) for i in range(7)])
rev=lambda m:int(f"{m:07b}"[::-1],2)
def canon(a,b,c):
    t=(a,b,rev(c))
    return min(tuple(sorted(t)),tuple(sorted(rev(m) for m in t)))

# A single missing gap on either long leg can be placed on lambda: inputs
# and dual output are symmetric invariant weights. Record the canonical key
# rather than transferring a facet between orientations.
cases=[(127,6,127)]+[(127^(1<<j),7,127) for j in range(7)]+[(127,7,127)]
assert len({canon(*t) for t in cases+[(127,5,127)]})==10
print("Verified",total,"puzzle identities; nine new oriented classes:",cases,flush=True)

lib=C.CDLL(find_library("z3"))
P,Str=C.c_void_p,C.c_char_p
def bind(n,r,*a):
    f=getattr(lib,"Z3_"+n); f.restype,f.argtypes=r,a
    return f
cfg=bind("mk_config",P)()
mkctx=bind("mk_context",P,P); free=bind("del_context",None,P)
ev=bind("eval_smtlib2_string",Str,P,Str)
def lin(v,ns):
    ts=[s if c==1 else f"(- {s})" if c==-1 else f"(* {int(c)} {s})"
        for c,s in zip(v,ns) if c]
    return "0" if not ts else ts[0] if len(ts)==1 else "(+ "+" ".join(ts)+")"
def join(op,ts):
    ts=list(ts)
    return ("true" if op=="and" else "false") if not ts else ts[0] if len(ts)==1 else "("+op+" "+" ".join(ts)+")"
def model(text,ns):
    vv={k:int(s.replace("(- ","-").replace(")","")) for k,s in
        re.findall(r"\(([a-z]+\d*)\s+(\(- \d+\)|\d+)\)",text)}
    return np.array([vv[k] for k in ns],dtype=int)
def primitive(a):
    g=int(np.gcd.reduce(np.abs(a)))
    return tup(a//g) if g else tup(a)

# Exact class reduction. If opposite positive multiples of two slacks agree
# modulo the current equations, both vanish on every feasible point. Keep
# only free original integer coordinates; verify the reconstruction matrix.
def chart(t):
    nz=[(m>>i)&1 for m in t for i in range(7)]
    eq=[a for active,a in zip(nz,gaps) if not active and np.any(a)]
    while True:
        mat=sp.Matrix([tup(a) for a in eq]) if eq else sp.zeros(0,dim)
        rr,piv=mat.rref()
        fi=[i for i in range(dim) if i not in piv]
        A=np.zeros((dim,len(fi)),dtype=int); A[fi,:]=np.eye(len(fi),dtype=int)
        for k,i in enumerate(piv):
            vv=[-rr[k,j] for j in fi]
            assert all(v.q==1 for v in vv)
            A[i,:]=list(map(int,vv))
        assert not eq or not np.any(np.array(eq)@A)
        seen={primitive(a):k for k,a in enumerate(S@A) if np.any(a)}
        add=[S[k] for v,k in seen.items() if next(z for z in v if z)>0 and tuple(-z for z in v) in seen]
        if not add: return A,fi,nz
        eq+=add

ar7=[a for a in product((-1,0,1),repeat=7) if sum(a)==0]
ar6=[a for a in product((-1,0,1),repeat=6) if sum(a)==0]
pairs=np.array([a+b for a,b in product(ar7,ar6) if any(a+b)],dtype=np.int16)
moves0=np.column_stack((np.zeros((len(pairs),15),dtype=np.int16),pairs))
base0=(np.abs(pairs[:,:7]).sum(axis=1)<=2)&(np.abs(pairs[:,7:]).sum(axis=1)<=2)
pure=np.abs(pairs).sum(axis=1)==2
moves0=np.vstack((moves0,2*moves0[pure]))
base0=np.concatenate((base0,np.ones(np.count_nonzero(pure),dtype=bool)))
assert not np.any(moves0@bd.T)
def cg(m,t):
    return 8*(m&((1<<t)-1)).bit_count()-t*m.bit_count()
gapF={h:tuple(sign*cg(m,j) for m,sign in zip(h,(1,1,-1)) for j in range(1,8)) for h in F}
def enumerate_hives(v,limit=12):
    l,mu0,n=(tup(np.array(w)@v) for w in (lam,mu,nu))
    curr=v.copy(); pts=[]
    def rec(r,c1,c2,c3,A,B):
        if r==8:
            if (c1,c2,c3)==mu0[:3]: pts.append(curr.copy())
            return
        d=n[r]-l[r]; gg=l[r-1]-l[r] if r else d
        if d>gg+A+B:return
        for z in range(max(0,d-gg-A),min(mu0[2]-c3,c2-c3,d)+1):
            for b in range(max(0,d-z-gg,d-z-(mu0[0]-c1)),min(d-z,mu0[1]-c2,c1-c2)+1):
                if r: curr[14+r]=b
                if r>=2: curr[20+r]=z
                rec(r+1,c1+d-z-b,c2+b,c3+z,d-z-b,b)
                if len(pts)>=limit:return
    rec(0,0,0,0,0,0); return pts

def project(t,deadline):
    A,fi,nz=chart(t); ctx=mkctx(cfg)
    def smt(s):
        o=ev(ctx,s.encode()).decode().strip()
        if "(error " in o: raise RuntimeError(o[:1000])
        return o
    red=S@A
    U=np.array(sorted(set(map(tup,red))-{(0,)*len(fi)}))
    uid={tup(a):i for i,a in enumerate(U)}
    ixr=[uid.get(tup(a),-1) for a in red]
    supports={h:tuple(sorted(ixr[j] for j in ids if ixr[j]>=0)) for h,ids in masks.items()}
    active=[i for i,z in enumerate(nz) if z]
    G=defaultdict(list)
    for h,v in gapF.items(): G[tuple(v[i] for i in active)].append(h)
    mins=[]; grid=np.empty((len(G),len(active)),dtype=np.int16)
    for v in sorted(G,key=lambda v:(sum(v),v)):
        if mins and np.any(np.all(grid[:len(mins)]<=v,axis=1)): continue
        grid[len(mins)]=v
        h=min(G[v],key=lambda h:(len(supports[h]),h))
        assert np.array_equal(8*(F[h]@H@A),np.array(v)@(gaps[active]@A))
        mins.append(h)
    valid=np.all(moves0[:,fi]@A.T==moves0,axis=1)
    M=moves0[valid][:,fi]
    loss=np.maximum(0,-M@U.T).astype(np.int16)
    neg=np.array([next(int(v) for v in r if v)<0 for r in M])
    size=np.count_nonzero(loss,axis=1)
    ns=[f"v{i}" for i in range(len(fi))]
    cmd=["(set-option :print-success false)"]+[f"(declare-const {s} Int)" for s in ns]
    cmd += [f"(define-fun s{i} () Int {lin(v,ns)})\n(assert (>= s{i} 0))" for i,v in enumerate(U)]
    cmd += ["(assert (>= "+lin(v,ns)+" 1))" for v in np.vstack((gaps[active],ds))@A]
    # It suffices to impose just the Pareto-minimal strict margins on this
    # positive gap support. Keep the smaller puzzle clauses when possible.
    clauses=[]
    for s in sorted({frozenset(supports[h]) for h in mins},key=lambda s:(len(s),tuple(sorted(s)))):
        if not any(a<=s for a in clauses): clauses.append(s)
    for s in clauses: cmd.append("(assert "+join("or",[f"(>= s{i} 1)" for i in s])+")")
    selectors={}
    for j,h in enumerate(mins):
        c=Counter(supports[h])
        terms=[f"(< s{i} {2 if m==1 else 1})" for i,m in c.items()]
        singles=[f"(>= s{i} 1)" for i,m in c.items() if m==1]
        if len(singles)>1:terms.append("((_ at-most 1) "+" ".join(singles)+")")
        cmd.append(f"(define-fun f{j} () Bool {join('and',terms)})")
        selectors[h]=f"f{j}"
    def req(row):
        return tuple((int(i),int(row[i])) for i in np.flatnonzero(row))
    def pred(rr):
        return join("and",[f"(>= s{i} {k})" for i,k in rr])
    def ban(rr):
        return "(assert (not "+pred(rr)+"))"
    cuts=set(); pos=[]
    for k in np.flatnonzero(base0[valid]):
        rr=req(loss[k])
        if neg[k]:
            if rr not in cuts:cmd.append(ban(rr));cuts.add(rr)
        else: pos.append(pred(rr))
    if len(pos)>2: cmd.append("(assert ((_ at-most 2) "+" ".join(pos)+"))")
    smt("\n".join(cmd))
    cleared=set(); ref=0
    queue=[mins]
    while queue and monotonic()<deadline:
        group=queue.pop(0)
        smt("(set-option :timeout 1700)\n(push)\n(assert "+join("or",[selectors[h] for h in group])+")")
        ans=smt("(check-sat)")
        if ans=="sat": v=model(smt("(get-value ("+" ".join(ns)+"))"),ns)
        smt("(pop)")
        if ans=="unsat":
            cleared.update(group); continue
        if ans!="sat":
            if len(group)>1:
                k=len(group)//2
                queue.extend((group[:k],group[k:]))
            continue
        orig=A@v
        assert min(U@v)>=0 and any(F[h]@H@orig==1 for h in group)
        ii=np.flatnonzero(np.all(loss<=U@v,axis=1))
        nn=sorted((i for i in ii if neg[i]),key=lambda i:(size[i],i))[:24]
        pp=sorted((i for i in ii if not neg[i]),key=lambda i:(size[i],i))[:10]
        cand={req(loss[i]) for i in nn}
        cand.update(sorted({req(np.maximum.reduce(loss[list(c)])) for c in combinations(pp,3)},
                           key=lambda r:(len(r),r))[:15])
        if not cand:
            pts=enumerate_hives(orig)
            assert all(np.min(S@w)>=0 and np.array_equal(bd@w,bd@orig) for w in pts)
            if len(pts)==3:
                # Find three independent rational displacements at this
                # precise boundary, without relying on the dimension proxy.
                zz=[f"z{i}" for i in range(len(fi))]
                text=[f"(declare-const {z} Int)" for z in zz+["den"]]+["(assert (>= den 1))"]
                text += [f"(assert (= {lin(w,zz)} 0))" for w in bd@A]
                text += [f"(assert (>= (+ {lin(w,zz)} (* {int(w@v)} den)) 0))" for w in U]
                smt("(push)\n"+"\n".join(text))
                vec=[]; nums=[(1,tup(H@orig))]
                for _ in range(3):
                    orth=sp.Matrix(vec).nullspace() if vec else list(sp.eye(len(fi)).columnspace())
                    nrm=[tuple(int(z*sp.ilcm(*[b.q for b in a])) for z in a) for a in orth]
                    smt("(push)\n(assert "+join("or",[f"(distinct {lin(w,zz)} 0)" for w in nrm])+")")
                    ok=smt("(check-sat)")
                    if ok!="sat":smt("(pop)");break
                    ss=model(smt("(get-value ("+" ".join(zz+["den"])+"))"),zz+["den"])
                    smt("(pop)")
                    z,den=ss[:-1],int(ss[-1]); w=A@(den*v+z)
                    assert np.min(S@w)>=0 and np.array_equal(bd@w,den*(bd@orig))
                    vec.append(tup(z));nums.append((den,tup(H@w)))
                smt("(pop)")
                print("EXACT THREE",t,[tup(np.array(w)@orig) for w in (lam,mu,nu)],
                      "base hives",[tup(H@w) for w in pts],"rational witnesses",nums,
                      "affine rank",sp.Matrix([tup(H@A@np.array(a)) for a in vec]).rank(),flush=True)
                free(ctx);return len(cleared),len(mins),True
            if len(pts)<3:
                assert pts
                smt("(assert (not "+join("and",[f"(= {lin(a,ns)} {int(a@v)})" for a in bd@A])+"))")
                queue.insert(0,group);continue
            mm=[(w-orig)[fi] for w in pts if np.any(w-orig)]
            cand={req(np.maximum(0,-U@m)) for m in mm if next(z for z in m if z)<0}
            if not cand:
                cand={req(np.maximum.reduce([np.maximum(0,-U@m) for m in c])) for c in combinations(mm[:7],3)}
        fresh=cand-cuts
        assert fresh
        smt("\n".join(ban(rr) for rr in sorted(fresh)));cuts.update(fresh);ref+=1
        queue.insert(0,group)
    print("Physical class",t,"invariant key",canon(*t),"chart variables",len(fi),
          "minimal margins",len(mins),"exactly empty",len(cleared),"refinements",ref,
          "cleared by rank",sorted(Counter(h[0].bit_count() for h in cleared).items()),
          "elapsed",round(monotonic()-start,1),flush=True)
    if 0<len(cleared)<len(mins):
        print("Partial exact mask set (hex index in sorted minimal representatives):",
              hex(sum(1<<j for j,h in enumerate(sorted(mins)) if h in cleared)),flush=True)
    free(ctx)
    return len(cleared),len(mins),False

out=[]
for k,t in enumerate(cases):
    left=251-(monotonic()-start)
    if left<3:break
    a,b,c=project(t,monotonic()+left/(len(cases)-k))
    out.append((t,a,b))
    if c: break
print("Completed physical classes:",[t for t,a,b in out if a==b],
      "partial or unattempted classes:",[t for t in cases if t not in [s for s,a,b in out if a==b]],
      "total newly empty minimal-margin projections",sum(a for t,a,b in out))
```
