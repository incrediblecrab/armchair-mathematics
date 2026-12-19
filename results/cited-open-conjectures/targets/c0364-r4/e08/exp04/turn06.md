```python
from ctypes import CDLL, CFUNCTYPE, c_void_p, c_int, c_uint, c_long, c_char_p
from ctypes.util import find_library
from itertools import combinations, combinations_with_replacement
from functools import reduce, lru_cache
from collections import Counter
from math import gcd
from time import monotonic
import numpy as np
import sympy as sp
import base64, json, zlib

start = monotonic()
P,I,U=c_void_p,c_int,c_uint
def bind(lib,name,result,*args):
    f=getattr(lib,name)
    f.restype,f.argtypes=result,args
    return f
isl=CDLL(find_library("isl"))
def ib(name,result,*args):
    return bind(isl,"isl_"+name,result,*args)
ic=ib("ctx_alloc",P)()
read=ib("basic_set_read_from_str",P,P,c_char_p)
space=ib("basic_set_get_space",P,P)
local=ib("local_space_from_space",P,P)
alloc=ib("constraint_alloc_inequality",P,P)
setc=ib("constraint_set_coefficient_si",P,P,I,I,I)
add=ib("basic_set_add_constraint",P,P,P)
proj=ib("basic_set_project_out",P,P,I,U,U)
red=ib("basic_set_remove_redundancies",P,P)
rat=ib("basic_set_is_rational",I,P)
dim=ib("basic_set_dim",I,P,I)
free=ib("basic_set_free",P,P)
freec=ib("constraint_free",P,P)
freev=ib("val_free",P,P)
num=ib("val_get_num_si",c_long,P)
den=ib("val_get_den_si",c_long,P)
coeff=ib("constraint_get_coefficient_val",P,P,I,I)
konst=ib("constraint_get_constant_val",P,P)
iseq=ib("constraint_is_equality",I,P)
CB=CFUNCTYPE(I,P,P)
foreach=ib("basic_set_foreach_constraint",I,P,CB,P)
def prim(r):
    r=tuple(map(int,r))
    g=reduce(gcd,map(abs,r),0)
    return tuple(x//g for x in r) if g>1 else r
def region(rows,n,elim=0):
    p=read(ic,("{ rat: ["+",".join("u"+str(i) for i in range(n))+"] }").encode())
    for r in rows:
        c=alloc(local(space(p)))
        for j,v in enumerate(r):
            if v: c=setc(c,3,j,int(v))
        p=add(p,c)
    if elim: p=proj(p,3,n-elim,elim)
    p=red(p)
    assert p and rat(p)==1 and dim(p,4)==0
    out=[]
    def iv(v):
        assert v and den(v)==1
        z=num(v)
        freev(v)
        return z
    @CB
    def take(c,_):
        eq=iseq(c)
        r=prim(iv(coeff(c,3,i)) for i in range(n-elim))
        k=iv(konst(c))
        freec(c)
        if k or eq<0: return -1
        out.append(r)
        if eq: out.append(tuple(-v for v in r))
        return 0
    assert foreach(p,take,None)==0
    free(p)
    return sorted(set(out))
a,b,c,d,e,f,r1,r2,r3,r4,r5,x,y,z,t=np.eye(15,dtype=np.int64)
zero=0*a
A=[a,b,c,zero,zero,zero]
R=[a+b+c+d+e+f-r1-r2-r3-r4-r5,r1,r2,r3,r4,r5]
D=[r-p for r,p in zip(R,A)]
s=f-D[5]-z-t
v=e-x-y-D[4]+s
rows=[(D[0],zero,zero),(D[1]-x,x,zero),(D[2]-y-z,y,z),
      (D[3]-v-t,v,t),(zero,D[4]-s,s),(zero,zero,D[5])]
ineq=[a-b,b-c,c,d-e,e-f,f,R[-1]]+[i-j for i,j in zip(R,R[1:])]
prev=seen=[zero,zero,zero]
for i,row in enumerate(rows):
    ineq.extend(row)
    for k in (1,2): ineq.append(seen[k-1]-seen[k]-row[k])
    if i:
        for k in range(3): ineq.append(A[i-1]-A[i]+sum(prev[:k])-sum(row[:k+1]))
    seen=[p+q for p,q in zip(seen,row)]
    prev=row
ineq=sorted(set(prim(r) for r in ineq if any(r)))
S=region(ineq,15,4)
W=[]
for j in range(4):
    perm=list(range(11))+[11+j]+[11+i for i in range(4) if j!=i]
    bds=region([tuple(r[i] for i in perm) for r in ineq],15,3)
    widths={prim(-u[-1]*l[i]+l[-1]*u[i] for i in range(11))
            for l in bds if l[-1]>0 for u in bds if u[-1]<0}
    wr=region([r+(0,) for r in S]+[r+(-1,) for r in widths],12)
    W.append({prim(r[:-1]) for r in wr if r[-1]<0})
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
inds=sp.Matrix(S).T.rref()[1]
assert len(inds)==11
mat=sp.Matrix([S[i] for i in inds]).inv()
rays=[]
for j in range(11):
    col=mat[:,j]
    l=sp.ilcm(*[v.q for v in col])
    rays.append((prim(v*l for v in col),2047^(1<<j)))
rest=[f for i,f in enumerate(S) if i not in inds]
idx=11
while rest:
    def cost(f):
        vs=[dot(f,r) for r,m in rays]
        return sum(x<0 for x in vs)*sum(x>0 for x in vs)
    f=min(rest,key=cost)
    rest.remove(f)
    vals=[dot(f,r) for r,m in rays]
    pos=[i for i,v in enumerate(vals) if v>0]
    neg=[i for i,v in enumerate(vals) if v<0]
    out=[(r,m if vals[i]>0 else m|(1<<idx)) for i,(r,m) in enumerate(rays) if vals[i]>=0]
    for i in pos:
        r,m=rays[i]
        for j in neg:
            s,n=rays[j]
            face=m&n
            if face.bit_count()<9 or any(k!=i and k!=j and face&~h==0 for k,(_,h) in enumerate(rays)):
                continue
            out.append((prim(vals[i]*b-vals[j]*a for a,b in zip(r,s)),face|(1<<idx)))
    rays=out
    idx+=1
V=[r for r,m in rays]
def mask(f): return sum(1<<j for j,r in enumerate(V) if dot(f,r)==0)
def maximal(ms):
    out=[]
    for m in sorted(set(ms),key=lambda m:(-m.bit_count(),m)):
        if not any(m&~n==0 for n in out): out.append(m)
    return out
faces=[(1<<len(V))-1]
for w in W:
    zz=maximal(map(mask,w))
    faces=maximal(m&n for m in faces for n in zz)
sm=[mask(f) for f in S]
FM=sorted(sum(1<<i for i,n in enumerate(sm) if m&~n==0) for m in faces)
assert (len(S),len(V),len(FM))==(76,25,479)
blob=base64.b85encode(zlib.compress(json.dumps([S,FM],separators=(",",":")).encode(),9)).decode()
print("Reusable [support forms, maximal point-face tight-facet masks]:",blob,flush=True)

# For fixed tau and a base tableau of the tail, g_i=tau_i-tau_{i+1}
# must exceed a label-specific componentwise minimum. For the hook, j is
# the row of its only 2. For cells, j is the row of the last cell.
def labels(kind,tail):
    k=3 if kind=="hook" else 2
    L=[]
    for cells in combinations_with_replacement(range(8),k):
        d=tuple(cells.count(i) for i in range(8))
        if d[6:]!=tail: continue
        for j in sorted(set(cells)):
            if kind=="hook":
                if not any(d[:j]): continue
                m=tuple(max(0,x-int(i+1==j)) for i,x in enumerate(d))
                vec=d
            else:
                m=tuple(max(0,int(i==j),x-(d[i+1] if i<7 else 0)) for i,x in enumerate(d))
                vec=d+tuple(int(i==j) for i in range(8))
            if m[6]<=tail[0]-tail[1] and m[7]<=tail[1]:
                L.append((d,j,m[:6],vec))
    return L

Z=CDLL(find_library("z3"))
zc=bind(Z,"Z3_mk_context",P,P)(bind(Z,"Z3_mk_config",P)())
ev=bind(Z,"Z3_eval_smtlib2_string",c_char_p,P,c_char_p)
def smt(s):
    v=ev(zc,s.encode()).decode().strip()
    if "error" in v: raise RuntimeError(v)
    return v
def plus(xs):
    xs=list(xs)
    return "(+ "+" ".join(xs)+")" if xs else "0"
def OR(xs):
    xs=list(xs)
    return "(or "+" ".join(xs)+")" if xs else "false"
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
FMidx=[tuple(bits(m)) for m in FM]
X=["x%d"%i for i in range(11)]
def lin(r):
    return plus(x if v==1 else f"(* {v} {x})" for v,x in zip(r,X) if v)
init=["(set-option :timeout 450)"]+[f"(declare-const {x} Int)" for x in X]
init += [f"(define-fun s{i} () Int {lin(r)})" for i,r in enumerate(S)]
init += [f"(define-fun f{j} () Int {lin(tuple(map(sum,zip(*(S[i] for i in inds)))))})"
         for j,inds in enumerate(FMidx)]
init+=["(assert (>= x2 1))","(assert (>= x5 1))"]
assert not smt("\n".join(init))
MA=np.array(S,dtype=np.int64)
def coll(a,b,c):
    u=[y-x for x,y in zip(a,b)]
    v=[y-x for x,y in zip(a,c)]
    if not any(u): return True
    j=next(i for i,x in enumerate(u) if x)
    return all(u[j]*y==v[j]*x for x,y in zip(u,v))
def test(kind,tail):
    L=labels(kind,tail)
    st=Counter()
    if len(L)<3: return st,True
    k=3 if kind=="hook" else 2
    H=np.array([MA[:,6:]@np.array(l[0][1:6]) for l in L])
    G=np.array([l[2] for l in L])
    loss=[[sum(1<<int(i) for i in np.flatnonzero(h<q)) for q in H] for h in H]
    tot=f"(- (+ {plus(X[:6])} {k-sum(tail)}) {plus(X[6:])})"
    tau=[tot]+X[6:]+list(map(str,tail))
    ini=["(push)"]+[f"(define-fun g{i} () Int (- {tau[i]} {tau[i+1]}))" for i in range(6)]
    assert not smt("\n".join(ini))
    done=True
    for ids in combinations(range(len(L)),3):
        if monotonic()-start>248:
            done=False
            break
        if coll(*(L[i][3] for i in ids)): continue
        st["noncollinear"]+=1
        a,b,c=ids
        hh=np.maximum(np.maximum(H[a],H[b]),H[c])
        gg=np.maximum(np.maximum(G[a],G[b]),G[c])
        forced=np.all(H<=hh,axis=1)&np.all(G<=gg,axis=1)
        if forced.sum()>3:
            st["fourth_forced"]+=1
            continue
        losses=[loss[i][a]|loss[i][b]|loss[i][c] for i in ids]
        lost=losses[0]|losses[1]|losses[2]
        allowed=[]
        for l in set(losses):
            elig=[j for j,m in enumerate(FM) if m&l==0 and m&lost!=0]
            if not elig: break
            allowed.append(elig)
        else:
            ct=[j for j,m in enumerate(FM) if m&lost==0]
            h=hh.tolist()
            fv={}
            def fval(j):
                if j not in fv: fv[j]=sum(h[i] for i in FMidx[j])
                return fv[j]
            clauses=[f"(>= s{i} {v})" for i,v in enumerate(h)]
            clauses += [f"(>= g{i} {v})" for i,v in enumerate(gg)]
            for q in range(len(L)):
                if q in ids: continue
                clauses.append(OR([f"(< s{i} {H[q,i]})" for i in np.flatnonzero(H[q]>hh)]
                                +[f"(< g{i} {G[q,i]})" for i in np.flatnonzero(G[q]>gg)]))
            clauses += [f"(> f{j} {fval(j)})" for j in ct]
            # Add the (possibly very long) base-unit disjunctions only if needed.
            ans=smt("(push)\n(assert (and "+" ".join(clauses)+"))\n(check-sat)")
            if ans=="sat":
                clauses=[OR(f"(= f{j} {fval(j)})" for j in elig) for elig in allowed]
                ans=smt("(assert (and "+" ".join(clauses)+"))\n(check-sat)")
            st[ans]+=1
            if ans=="sat":
                print("SAT: verify by direct LR counting",kind,tail,[L[i] for i in ids],
                      smt("(get-value ("+" ".join(X)+"))"),flush=True)
                raise SystemExit
            assert not smt("(pop)")
            continue
        st["no_eligible_point_face"]+=1
    assert not smt("(pop)")
    return st,done

for kind in ["cells","hook"]:
    total=Counter()
    tails=[(2,0),(1,1),(1,0),(0,0)]
    if kind=="hook": tails=[(3,0),(2,1)]+tails
    for tail in tails:
        st,done=test(kind,tail)
        total.update(st)
        print(kind,tail,"complete",done,dict(st),"elapsed",round(monotonic()-start,1),flush=True)
        if not done: break
    print(kind,"total",dict(total),flush=True)
    if not done: break
```
