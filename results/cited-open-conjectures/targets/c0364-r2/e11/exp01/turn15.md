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
# Use one chart for all mu=(p+q,q,q,q) classes. In particular do not
# assume that two more vanished boundary gaps remove two independent
# internal heights. Cuts in this chart are shareable across classes.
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
R = np.zeros((84,45),dtype=int)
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
for o,path in enumerate(([(0,i) for i in range(9)],[(i,8) for i in range(9)],
                         [(i,i) for i in range(9)])):
    for m in range(1,256):
        b=m&-m; k=b.bit_length()-1
        B[o,m]=B[o,m^b]
        B[o,m,ix[path[k+1]]]+=1
        B[o,m,ix[path[k]]]-=1
F=[]; masks=[]; facets=[]; total=0
for I in range(1,255):
    ss=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        ss[J,K].append(s)
    for (J,K),spl in ss.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in spl:
            ids=[j for j in range(84) if s>>j&1]
            assert np.array_equal(lhs,R[ids].sum(axis=0))
            total+=1
        if len(spl)==1:
            F.append(lhs); masks.append(ids);facets.append((I,J,K))
assert total==9011 and len(F)==8499

# Equal final contents of 2,3,4 force all threes into rows 3..7
# and all twos into rows 2..6: apply the lattice inequalities for the
# last row and then the penultimate row. Each of the three letters
# has five possible rows; four cumulative counts suffice for each.
e=np.eye(28,dtype=int); zero=0*e[0]
ds=list(e[:8]); gs=list(e[8:15]); q=e[15]; p=sum(ds,zero)-4*q
lam=[sum(gs[i:],zero) for i in range(8)]
mu=[p+q,q,q,q]+[zero]*4
nu=[l+d for l,d in zip(lam,ds)]
T=[[zero]*4 for _ in range(8)]
for a in range(1,4):
    cum=[zero]+list(e[16+4*(a-1):20+4*(a-1)])+[q]
    for j in range(5): T[a+j][a]=cum[j+1]-cum[j]
for r in range(8): T[r][0]=ds[r]-sum(T[r][1:],zero)
H=np.array([sum((lam[r]+sum(T[r][:i],zero) for r in range(j)),zero)
            for i,j in V])
S=R@H
tup=lambda a:tuple(map(int,a))
U=np.array(sorted(set(map(tup,S))-{tup(zero)}))
uid={tup(a):i for i,a in enumerate(U)}
F=np.array(F)@H
assert not np.any(F[:,16:])
ids=[uid.get(tup(r),-1) for r in S]
supports=[tuple(sorted(ids[k] for k in m if ids[k]>=0)) for m in masks]
assert all(np.array_equal(U[list(s)].sum(axis=0),f) for s,f in zip(supports,F))
assert all(np.array_equal(sum((t[a] for t in T),zero),mu[a]) for a in range(4))

def minimize(bits):
    keep=[]
    for a in sorted(set(bits),key=lambda a:(a.bit_count(),a)):
        if not any((a&b)==b for b in keep): keep.append(a)
    return keep
def unpack(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a^=b
def supportcode(s):
    ct=Counter(s)
    return sum(1<<i for i in ct)+sum(1<<(len(U)+i) for i,m in ct.items() if m>=2)
signatures=list(map(supportcode,supports))
lowmask=(1<<len(U))-1
strict=minimize(a&lowmask for a in signatures)
one=minimize(signatures)
assert min(strict)>0
rev=lambda m:int(f"{m:07b}"[::-1],2)
def defect(m):
    return sum(k*(k-1)//2 for k in Counter((m>>i).bit_count() for i in range(8)).values())
def canon(t):
    x,y,z=t; u=(x,y,rev(z))
    return min(tuple(sorted(u)),tuple(sorted(rev(k) for k in u)))
orbits={}
for x,z in product(range(128),repeat=2):
    if defect(x)+defect(z)<=2:
        t=(x,9,z)
        orbits.setdefault(canon(t),t)
cases=list(orbits.values())
print("Identities",total,"physical facets",len(F),"nonzero slack forms",len(U),
      "minimal exact strict / margin-one tests",len(strict),len(one),
      "target orbits",len(cases),flush=True)

lib=C.CDLL(find_library("z3")); P=C.c_void_p; Str=C.c_char_p
def bind(n,r,*a):
    f=getattr(lib,"Z3_"+n); f.restype,f.argtypes=r,a
    return f
cfg=bind("mk_config",P)(); mkctx=bind("mk_context",P,P)
free=bind("del_context",None,P); ev=bind("eval_smtlib2_string",Str,P,Str)
ctx=mkctx(cfg)
def cmd(s,c=ctx):
    o=ev(c,s.encode()).decode().strip()
    if "(error " in o:raise RuntimeError(o[:1200])
    return o
def join(op,ts):
    ts=list(ts)
    return ("true" if op=="and" else "false") if not ts else ts[0] if len(ts)==1 else "("+op+" "+" ".join(ts)+")"
def lin(r,names):
    terms=[s if a==1 else f"(- {s})" if a==-1 else f"(* {int(a)} {s})"
           for a,s in zip(r,names) if a]
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
def model(ns,c=ctx):
    st=cmd("(get-value ("+" ".join(ns)+"))",c)
    d={k:int(a.replace("(- ","-").replace(")","")) for k,a in
       re.findall(r"\(([a-z]+\d*)\s+(\(- \d+\)|\d+)\)",st)}
    return np.array([d[k] for k in ns],dtype=int)
ns=[f"v{i}" for i in range(28)]
gaps=gs+[nu[i]-nu[i+1] for i in range(7)]
script=["(set-option :print-success false)"]+[f"(declare-const {s} Int)" for s in ns]
script += [f"(define-fun s{i} () Int {lin(r,ns)})\n(assert (>= s{i} 0))" for i,r in enumerate(U)]
script += [f"(assert (>= {lin(r,ns)} 1))" for r in ds+[p,q]]
for i,r in enumerate(gaps):
    script.append(f"(assert (>= {lin(r,ns)} 0))\n(define-fun g{i} () Bool (> {lin(r,ns)} 0))")
script += ["(assert "+join("or",[f"(>= s{i} 1)" for i in unpack(a)])+")" for a in strict]
# These are the UNION of the actual puzzle defect slices over all
# physical facets. Truncating multiplicities to two is exact at margin 1.
for j,a in enumerate(one):
    ss=list(unpack(a&lowmask)); doubles=set(unpack(a>>len(U)))
    terms=[f"(< s{i} {1 if i in doubles else 2})" for i in ss]
    singles=[f"(>= s{i} 1)" for i in ss if i not in doubles]
    if len(singles)>1:terms.append("((_ at-most 1) "+" ".join(singles)+")")
    script.append(f"(define-fun f{j} () Bool {join('and',terms)})")
script.append("(assert "+join("or",[f"f{j}" for j in range(len(one))])+")")
for j,(x,_,z) in enumerate(cases):
    sig=x|(z<<7)
    script.append(f"(define-fun c{j} () Bool "+join("and",[
        f"g{i}" if sig>>i&1 else f"(not g{i})" for i in range(14)])+")")

# Transferring one unit between any two allowed rows gives an interval
# of +/-1 in cumulative coordinates. Directions from different letters
# may act simultaneously. Pre-minimize the exact lex/count conditions.
ar=[(0,)*4]+[tuple(s*int(i<=k<j) for k in range(4))
             for i in range(5) for j in range(i+1,5) for s in (-1,1)]
M={a+b+c for a,b,c in product(ar,repeat=3) if any(a+b+c)}
M.update(tuple(2*v for v in m) for m in list(M) if sum(any(m[i:i+4]) for i in (0,4,8))==1)
M=np.array(sorted(M),dtype=np.int16)
loss=np.maximum(0,-M@U[:,16:].T).astype(np.int16)
negative=np.array([next(int(v) for v in m if v)<0 for m in M])
def code(r):
    return sum(((1<<int(k))-1)<<(8*int(i)) for i,k in enumerate(r) if k)
assert loss.max()<8
def pred(a):
    terms=[]
    while a:
        i=((a&-a).bit_length()-1)//8
        k=((a>>(8*i))&255).bit_length()
        terms.append(f"(>= s{i} {k})")
        a &= ~(255<<(8*i))
    return join("and",terms)
def ban(a):return "(assert (not "+pred(a)+"))"
codes=list(map(code,loss))
banned=minimize(codes[i] for i in np.flatnonzero(negative))
positive=Counter(codes[i] for i in np.flatnonzero(~negative))
surv=[]
for a,k in sorted(positive.items(),key=lambda z:(z[0].bit_count(),z[0])):
    if any((b&a)==b for b in banned):continue
    below=sum(n for b,n in surv if (a&b)==b)
    if below+k>=3:
        banned.append(a)
    else:
        surv.append((a,k))
script.extend(ban(a) for a in banned)
pp=[pred(a) for a,k in surv for _ in range(k)]
if len(pp)>2:script.append("(assert ((_ at-most 2) "+" ".join(pp)+"))")
cmd("\n".join(script))
cuts=set(banned)
print("Shared exact move conditions from",len(M),"directions:",
      len(cuts),"forbidden orthants,",len(pp),"positive predicates",
      "setup seconds",round(monotonic()-start,2),flush=True)

# Fixed-boundary solver checks all of the original rhombus inequalities.
# Enumerating to UNSAT is required to certify exactly three.
def fiber(v):
    c=mkctx(cfg); zs=[f"z{i}" for i in range(12)]
    cmd("\n".join([f"(declare-const {z} Int)" for z in zs]+[
        f"(assert (>= {lin(a[16:],zs)} {int(-a[:16]@v[:16])}))" for a in S]),c)
    out=[]
    while len(out)<10:
        ans=cmd("(check-sat)",c)
        if ans=="unsat": break
        assert ans=="sat"
        z=model(zs,c);out.append(z)
        cmd("(assert "+join("or",[f"(distinct {n} {t})" for n,t in zip(zs,z)])+")",c)
    free(c)
    return out
def certify(v,pts):
    import sympy as sp
    c=mkctx(cfg);zs=[f"z{i}" for i in range(12)]
    cmd("\n".join([f"(declare-const {z} Int)" for z in zs+["den"]]+["(assert (>= den 1))"]+
        [f"(assert (>= (+ {lin(a[16:],zs)} (* {int(a@v)} den)) 0))" for a in S]),c)
    dirs=[]; nums=[(1,tup(H@v))]
    for _ in range(3):
        orth=sp.Matrix(dirs).nullspace() if dirs else sp.eye(12).columnspace()
        normals=[[int(x*sp.ilcm(*[b.q for b in a])) for x in a] for a in orth]
        cmd("(push)\n(assert "+join("or",[f"(distinct {lin(w,zs)} 0)" for w in normals])+")",c)
        ans=cmd("(check-sat)",c)
        if ans!="sat":cmd("(pop)",c);break
        val=model(zs+["den"],c);cmd("(pop)",c)
        z,den=val[:-1],int(val[-1]);w=den*v.copy();w[16:]+=z
        assert min(S@w)>=0
        nums.append((den,tup(H@w)));dirs.append(tup(z))
    free(c)
    rank=sp.Matrix([tup(H[:,16:]@a) for a in dirs]).rank() if dirs else 0
    print("EXACT THREE",*[tup(np.array(w)@v) for w in (lam,mu,nu)],
          "margin-one labels",[facets[k] for k in np.flatnonzero(F@v==1)][:12],
          "base hives",[tup(H@np.r_[v[:16],a]) for a in pts],
          "rational hives (den,num)",nums,"certified affine rank",rank,flush=True)

# Broader moves for lazily separating models: all simultaneous signed
# unit changes of cumulative counts, using fast exact threshold bitsets.
wide=np.array([m for m in product((-1,0,1),repeat=12) if any(m)],dtype=np.int8)
wl=np.maximum(0,-wide@U[:,16:].astype(np.int8).T)
width=np.count_nonzero(wl,axis=1)
order=np.argsort(width,kind="stable")
wide=wide[order];wl=wl[order]
neg=np.array([next(int(v) for v in m if v)<0 for m in wide])
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
allbits=(1<<len(wide))-1
negbit=pack(neg)
low=[[pack(a<=k) for k in range(int(a.max()))] for a in wl.T]
def first(a,n):
    out=[]
    while a and len(out)<n:
        b=a&-a;out.append(b.bit_length()-1);a^=b
    return out
stats=Counter()
def refine(v):
    margins=F@v
    assert min(margins)==1 and min(S@v)>=0
    ok=allbits
    for a,k in zip(low,U@v):
        if k<len(a):ok &= a[k]
    nn=first(ok&negbit,24);pp=first(ok&~negbit,9)
    cand={code(wl[i]) for i in nn}
    pc=[code(wl[i]) for i in pp]
    cand.update(sorted({a|b|c for a,b,c in combinations(pc,3)},key=lambda a:(a.bit_count(),a))[:15])
    if not cand:
        stats["fixed fibers"]+=1
        pts=fiber(v)
        assert pts and all(min(S@np.r_[v[:16],z])>=0 for z in pts)
        if len(pts)==3:certify(v,pts);return True
        if len(pts)<3:
            cmd("(assert "+join("or",[f"(distinct {s} {a})" for s,a in zip(ns[:16],v[:16])])+")")
            return False
        dis=[z-v[16:] for z in pts if any(z!=v[16:])]
        def losses(m):
            a=np.maximum(0,-U[:,16:]@m)
            # Unbounded fallback: do not encode losses into 8-bit fields.
            return {i:int(k) for i,k in enumerate(a) if k}
        ng=[losses(m) for m in dis if next(z for z in m if z)<0]
        if not ng:
            dd=[losses(m) for m in dis[:7]]
            ng=[{i:max(a.get(i,0),b.get(i,0),c.get(i,0)) for i in a.keys()|b.keys()|c.keys()}
                for a,b,c in combinations(dd,3)]
        assert ng
        cmd("\n".join("(assert (not "+join("and",[f"(>= s{i} {k})" for i,k in a.items()])+"))" for a in ng))
        return False
    fresh=cand-cuts
    assert fresh
    cuts.update(fresh);cmd("\n".join(ban(a) for a in sorted(fresh)))
    return False

todo=deque([list(range(len(cases)))])
cleared=set();hit=False
while todo and monotonic()-start<248 and not hit:
    gg=todo.popleft()
    t0=monotonic()
    while monotonic()-start<250:
        ms=1700 if len(gg)>1 else 2600
        cmd(f"(set-option :timeout {ms})\n(push)\n(assert "+join("or",[f"c{j}" for j in gg])+")")
        ans=cmd("(check-sat)")
        if ans=="sat":v=model(ns)
        cmd("(pop)")
        if ans=="unsat":
            cleared.update(gg)
            print("Exact empty union:",[canon(cases[j]) for j in gg],
                  "cumulative",len(cleared),"sec",round(monotonic()-start,1),flush=True)
            break
        if ans=="sat":
            stats["model refinements"]+=1
            hit=refine(v)
            if hit:break
            if monotonic()-t0<(16 if len(gg)>1 else 10):continue
        if len(gg)>1:
            k=len(gg)//2;todo.extend((gg[:k],gg[k:]))
        else:
            stats["singleton not decided"]+=1
        break
print("Precisely closed class keys:",[canon(cases[i]) for i in sorted(cleared)])
print("Not closed:",[canon(t) for i,t in enumerate(cases) if i not in cleared],
      "refinements",dict(stats),"seconds",round(monotonic()-start,2))
```
