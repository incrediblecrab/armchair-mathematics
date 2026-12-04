```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from ctypes.util import find_library
import ctypes as C
import re
import time
import numpy as np

start = time.monotonic()
# Unmatched class, with NO bound on p, q, row lengths, or gaps.
# Test the empty combined projection by a necessary condition on its least
# hive. If there are exactly three hives, at the least one no decreasing
# displacement works and at most two increasing displacements work.
# UNSAT even with a finite displacement list proves the exact projected
# difference empty. SAT is refined, never reported as an exclusion.
V = [(i,j) for i in range(9) for j in range(i,9)]
idx = {v:k for k,v in enumerate(V)}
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
eid = {e:k for k,e in enumerate(E)}
R = np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d = op[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        R[k,idx[v]] += z

allow = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L=len(word)
    i=8-L
    out=[]
    def walk(s,left,d,top,mask):
        j=i+s
        a,b,c=(i,j),(i,j+1),(i+1,j+1)
        for bot,r,dl in allow:
            if bot!=word[s] or dl!=d:
                continue
            m=mask
            for z,u,v in ((bot,a,b),(r,b,c),(d,a,c)):
                if z==2:
                    if edge(u,v) not in eid:
                        break
                    m |= 1<<eid[edge(u,v)]
            else:
                if s==L-1:
                    if r<2:
                        out.append((top,r,left,m))
                else:
                    for dn,t,rr in allow:
                        if rr==r:
                            walk(s+1,left,dn,top+(t,),m)
    for d in (0,1):
        walk(0,d,d,(),0)
    return out
@cache
def puzzles(word):
    if not word:
        return [(0,0,0)]
    return [((J<<1)|r,(K<<1)|d,m|s)
            for top,r,d,m in strips(word) for J,K,s in puzzles(top)]

# Integer anchor coordinates: d_i=nu_i-lambda_i, seven lambda gaps,
# six #2's in rows 2..7, five #3's in rows 3..7. The bottom #3 is
# determined by equality of the two tail contents. No bottom #2 is possible:
# it would be read after the last #3, violating the lattice condition.
e=np.eye(26,dtype=int)
zero=0*e[0]
ds=list(e[:8])
g=list(e[8:15])
x=[zero]+list(e[15:21])+[zero]
q=sum(x,zero)
y=[zero,zero]+list(e[21:26])+[q-sum(e[21:26],zero)]
p=sum(ds,zero)-3*q
lam=[sum(g[i:],zero) for i in range(8)]
nu=[a+b for a,b in zip(lam,ds)]
mu=[p+q,q,q]+[zero]*5
rows=[(d-a-b,a,b) for d,a,b in zip(ds,x,y)]
H=np.array([sum((lam[t]+sum(rows[t][:i],zero) for t in range(j)),zero)
            for i,j in V])
S=R@H
B=np.zeros((3,256,45),dtype=int)
paths=[[(0,i) for i in range(9)],[(i,8) for i in range(9)],[(i,i) for i in range(9)]]
for t,path in enumerate(paths):
    for m in range(1,256):
        b=m&-m
        k=b.bit_length()-1
        B[t,m]=B[t,m^b]
        B[t,m,idx[path[k+1]]]+=1
        B[t,m,idx[path[k]]]-=1
F={}
identities=0
for I in range(1,255):
    sols=defaultdict(list)
    for J,K,ss in puzzles(tuple((I>>i)&1 for i in range(8))):
        sols[J,K].append(ss)
    for (J,K),ss in sols.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            assert np.array_equal(R[[j for j in range(84) if s>>j&1]].sum(axis=0),lhs)
            identities+=1
        if len(ss)==1:
            F[I,J,K]=lhs@H
assert len(F)==8499 and identities==9011

# Remove margins strictly dominated on this gap support. Keep the actual
# masks of the surviving identities; never carry offsets across a reversal.
def cg(m,t):
    return 8*(m&((1<<t)-1)).bit_count()-t*m.bit_count()
def form(h):
    I,J,K=h
    return tuple(cg(I,t) for t in range(1,8))+tuple(cg(J,t) for t in (1,3))+tuple(-cg(K,t) for t in range(1,8))
group=defaultdict(list)
for h in F:
    group[form(h)].append(h)
small=[]
A=np.empty((len(group),16),dtype=int)
for v in sorted(group,key=lambda v:(sum(v),v)):
    if small and np.any(np.all(A[:len(small)]<=v,axis=1)):
        continue
    A[len(small)]=v
    small.append(min(group[v],key=lambda h:(h[0].bit_count(),h)))
assert len(small)==1161

lib=C.CDLL(find_library("z3"))
P,T=C.c_void_p,C.c_char_p
def bind(n,r,*a):
    f=getattr(lib,"Z3_"+n)
    f.restype,f.argtypes=r,a
    return f
cfg=bind("mk_config",P)()
ctx=bind("mk_context",P,P)(cfg)
bind("del_config",None,P)(cfg)
ev=bind("eval_smtlib2_string",T,P,T)
def smt(s):
    out=ev(ctx,s.encode()).decode().strip()
    if "(error " in out:
        raise RuntimeError(out[:1200])
    return out
names=[f"v{i}" for i in range(26)]
def lin(v):
    terms=[]
    for a,s in zip(v,names):
        a=int(a)
        if a==1: terms.append(s)
        elif a==-1: terms.append(f"(- {s})")
        elif a: terms.append(f"(* {a} {s})")
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def ge(v,n):
    return f"(assert (>= {lin(v)} {n}))"
def conj(ls):
    return "true" if not ls else ls[0] if len(ls)==1 else "(and "+" ".join(ls)+")"
def coordmove(dx,dy):
    assert len(dx)==len(dy)==6 and sum(dx)==sum(dy)==0
    return (0,)*15+tuple(dx)+tuple(dy[:5])
def arrows():
    out=[(0,)*6]
    for i in range(6):
        for j in range(6):
            if i!=j:
                out.append(tuple(int(t==i)-int(t==j) for t in range(6)))
    return out
def works(m):
    delta=S@np.asarray(m)
    return conj([f"(>= s{k} {-int(v)})" for k,v in enumerate(delta) if v<0])
cmd=["(set-option :print-success false)","(set-option :timeout 3600)"]
cmd += [f"(declare-const {s} Int)" for s in names]
cmd += [f"(define-fun s{i} () Int {lin(v)})\n(assert (>= s{i} 0))" for i,v in enumerate(S)]
cmd += [ge(v,1) for v in g+[nu[i]-nu[i+1] for i in range(7)]+[p,q]+ds]
# Initially use only the cheap strict Horn constraints. Other constraints
# are separated exactly at integer models and retained for the whole run.
loaded={h for h in small if h[0].bit_count() in (1,7)}
cmd += [ge(F[h],1) for h in loaded]
moves={coordmove(a,b) for a,b in product(arrows(),repeat=2) if any(a) or any(b)}
moves.update(tuple(2*v for v in m) for m in list(moves) if sum(abs(v) for v in m)<=2)
positive=[]
for i,m in enumerate(sorted(moves)):
    pred=works(m)
    if next(v for v in m if v)<0:
        cmd.append(f"(assert (not {pred}))")
    else:
        cmd.append(f"(define-fun u{i} () Bool {pred})")
        positive.append(f"u{i}")
cmd.append("(assert ((_ at-most 2) "+" ".join(positive)+"))")
smt("\n".join(cmd))
print("Unmatched, verified puzzle identities:",identities,
      "necessary lex-anchor displacements:",len(moves),flush=True)

# Exact fixed-boundary enumeration, independently of the displacement sieve.
# Enumerate in row order, stopping only after finding four. If it returns
# three, the recursion exhausted every row-count array.
def hives(v,limit=4):
    d=list(map(int,v[:8]))
    gap=list(map(int,v[8:15]))
    Q=int(q@v)
    mu1=int((p+q)@v)
    out=[]
    def rec(r,c1,c2,c3,above1,above2,X,Y):
        if r==8:
            if (c1,c2,c3)==(mu1,Q,Q):
                assert X[0]==X[7]==Y[0]==Y[1]==0
                out.append(tuple(v[:15])+tuple(X[1:7])+tuple(Y[2:7]))
            return
        a=d[r]
        gg=gap[r-1] if r else sum(d)
        if a>gg+above1+above2:
            return
        for z in range(max(0,a-gg-above1),min(Q-c3,c2-c3,a)+1):
            for b in range(max(0,a-z-gg,a-z-(mu1-c1)),min(a-z,Q-c2,c1-c2)+1):
                u=a-z-b
                rec(r+1,c1+u,c2+b,c3+z,u,b,X+[b],Y+[z])
                if len(out)>=limit:
                    return
    rec(0,0,0,0,0,0,[],[])
    return out

# 35 labeled tests, non-prefix representatives first within a rank. The
# constraints on one margin cover the UNION of all its defect slices:
# the verified puzzle identity and integrality make the slices disjoint.
targets=sorted(small,key=lambda h:(h[0].bit_count(),h[0]==h[1]==h[2],-h[0],h[1],h[2]))[:35]
M=np.array([F[h] for h in small])
stats=Counter()
cleared=[]
for h in targets:
    if time.monotonic()-start>248:
        break
    t0=time.monotonic()
    refinements=0
    while True:
        smt("(push)\n(assert (= "+lin(F[h])+" 1))")
        ans=smt("(check-sat)")
        if ans!="sat":
            smt("(pop)")
            status="EMPTY" if ans=="unsat" else "UNKNOWN"
            break
        model=smt("(get-value ("+" ".join(names)+"))")
        smt("(pop)")
        vals={int(i):int(a.replace("(- ","-").replace(")",""))
              for i,a in re.findall(r"\(v(\d+)\s+(\(- \d+\)|\d+)\)",model)}
        assert len(vals)==26,model
        v=np.array([vals[i] for i in range(26)],dtype=int)
        assert np.min(S@v)>=0 and F[h]@v==1
        violated=np.flatnonzero(M@v<1)
        if len(violated):
            add={small[i] for i in violated}-loaded
            assert add
            loaded.update(add)
            smt("\n".join(ge(F[a],1) for a in add))
        else:
            pts=hives(v)
            assert all(np.min(S@np.array(pt))>=0 for pt in pts)
            if len(pts)<4:
                assert len(pts)>=1
                status="EXACT_COUNT_"+str(len(pts))
                print("Strict boundary:",tuple(lam_i@v for lam_i in lam),
                      tuple(mu_i@v for mu_i in mu),tuple(nu_i@v for nu_i in nu),
                      "anchor",v.tolist(),"complete integer coordinates",pts,flush=True)
                break
            ds0=[tuple(int(z) for z in np.array(pt)-v) for pt in pts if tuple(v)!=pt]
            neg=[m for m in ds0 if next(z for z in m if z)<0]
            cut=works(neg[0]) if neg else conj([works(m) for m in ds0[:3]])
            assert neg or len(ds0)>=3
            smt("(assert (not "+cut+"))")
        refinements+=1
        if time.monotonic()-t0>8 or time.monotonic()-start>248:
            status="UNFINISHED"
            break
    stats[status]+=1
    if status=="EMPTY":
        cleared.append(h)
    print(h,status,"refinements",refinements,"sec",round(time.monotonic()-t0,2),flush=True)
    if status=="EXACT_COUNT_3":
        break
print("Exact empty joint projections (actual I,J,K masks):",cleared)
print("Status:",dict(stats),"unattempted",len(targets)-sum(stats.values()),
      "strict inequalities loaded",len(loaded),"elapsed",round(time.monotonic()-start,2))
```
