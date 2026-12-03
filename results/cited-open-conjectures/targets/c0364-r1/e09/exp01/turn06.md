```python
from itertools import combinations, product
from functools import lru_cache, reduce
from math import gcd
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, re, time
import numpy as np

# Joint leading triple plateau, with NO trailing plateau, support, or
# deficit pattern imposed. Try four-hive seeds before any ray splitting.
# A covered B subtracts the single feasible delta_1=0 boundary B-seed.
start=time.monotonic()
@lru_cache(None)
def tableaux(l,m,v,cap):
    if (sum(l)+sum(m)!=sum(v) or any(x>y for x,y in zip(l,v))
        or min(v)<0 or any(x<y for x,y in zip(v,v[1:]))): return ()
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,l[i]-1,-1)]
    t={}; u=[0]*len(m); out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple("".join(str(1+t[i,j]) for j in range(l[i],v[i]))
                             for i in range(len(v))))
            return
        i,j=cells[k]
        for s in range(t.get((i-1,j),-1)+1,min(i,t.get((i,j+1),len(m)-1))+1):
            if u[s]==m[s] or (s and u[s]>=u[s-1]): continue
            t[i,j]=s; u[s]+=1
            visit(k+1)
            u[s]-=1; del t[i,j]
            if len(out)==cap: break
    visit(0)
    return tuple(out)

N=14
E=np.eye(N,dtype=int)
def boundary(y,t):
    def side(g):
        g=(0,0)+tuple(g)
        return tuple(sum(g[i:]) for i in range(8))
    l,m=side(y[:5]),side(y[5:10])
    d=(0,t,2*t,3*t)+tuple(y[10:])+(0,)
    return l,m,tuple(l[i]+m[i]+d[i]-d[i+1] for i in range(8))
P=np.array([boundary([0]*N,1)]+[boundary(e,0) for e in E],dtype=int).transpose(1,2,0)
Crows=set(); cone=set(); nh=0
def add(a,k):
    a=tuple(map(int,a))
    Crows.add((a[0]-k,)+a[1:]); cone.add((0,)+a[1:])
for r in range(1,8):
    S=list(combinations(range(8),r))
    sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
    by={}
    for s in S: by.setdefault(sum(sh[s]),[]).append(s)
    vv={s:P[:,s,:].sum(axis=1) for s in S}
    for i,j in product(S,repeat=2):
        for k in by.get(sum(sh[i])+sum(sh[j]),()):
            if len(tableaux(sh[i],sh[j],sh[k],2))==1:
                nh+=1; add(vv[i][0]+vv[j][1]-vv[k][2],1)
assert nh==8499
G=P[:,:7]-P[:,1:]
for g in G.reshape(-1,N+1): add(g,0)
for p in P: add(p[7],0)
for si in (0,1):
    a=P[si,0].copy(); a[0]-=5; Crows.add(tuple(a))
for i in range(10,14): Crows.add((-(2 if i<13 else 1),)+tuple(E[i]))

ptr=ct.c_void_p; ci=ct.c_int; cs=ct.c_char_p
def api(lib,name,ret,*args):
    f=getattr(lib,name); f.restype=ret; f.argtypes=args
    return f
isl=ct.CDLL(ctypes.util.find_library("isl"))
ia=lambda n,r,*args:api(isl,"isl_"+n,r,*args)
ic=ia("ctx_alloc",ptr)()
rd=ia("basic_set_read_from_str",ptr,ptr,cs)
red=ia("basic_set_remove_redundancies",ptr,ptr)
CB=ct.CFUNCTYPE(ci,ptr,ptr)
each=ia("basic_set_foreach_constraint",ci,ptr,CB,ptr)
const=ia("constraint_get_constant_val",ptr,ptr)
coef=ia("constraint_get_coefficient_val",ptr,ptr,ci,ci)
iseq=ia("constraint_is_equality",ci,ptr)
num=ia("val_get_num_si",ct.c_long,ptr); vf=ia("val_free",ptr,ptr)
cf=ia("constraint_free",ptr,ptr); bf=ia("basic_set_free",ptr,ptr)
names=["x"+str(i) for i in range(N)]
def compact(rows):
    by={}
    for row in rows:
        a=tuple(map(int,row[1:])); c=int(row[0])
        g=reduce(gcd,map(abs,a),0)
        if not g:
            assert c>=0
            continue
        a=tuple(i//g for i in a); c//=g
        by[a]=min(by.get(a,c),c)
    return [(v,)+k for k,v in sorted(by.items())]
def facets(rows):
    def expr(h):
        return str(h[0])+"".join(("+" if a>0 else "-")+str(abs(a))+"*"+s
                                for a,s in zip(h[1:],names) if a)+" >= 0"
    b=red(rd(ic,("{ ["+",".join(names)+"] : "+" and ".join(map(expr,compact(rows)))+" }").encode()))
    assert b
    out=[]
    def get(v):
        x=num(v); vf(v); return x
    @CB
    def collect(c,_):
        h=(get(const(c)),)+tuple(get(coef(c,3,i)) for i in range(N))
        out.append(h)
        if iseq(c): out.append(tuple(-v for v in h))
        cf(c); return 0
    assert each(b,collect,None)==0
    bf(b)
    return sorted(set(out))
C=facets(Crows); H=facets(cone)
assert all(h[0]==0 for h in H)
A=np.array([h[1:] for h in H],dtype=np.int32)
print("joint leading 3 plateau; residual facets",len(C),"subtraction cone facets",len(H),
      "seconds",round(time.monotonic()-start,2),flush=True)

# Exact minimum of each cone linear form over the linear (cost-relaxed)
# residual set is not necessary; any certified lower bound is sufficient.
lower={row[1:]:-row[0] for row in compact(Crows)}
lb=np.array([lower.get(tuple(h),-10000) for h in A])
assert np.all(lb>-10000)
def yfor(l,m,v):
    d=np.cumsum([a+b-c for a,b,c in zip(l,m,v)])
    return tuple(l[i]-l[i+1] for i in range(2,7))+tuple(m[i]-m[i+1] for i in range(2,7))+tuple(map(int,d[3:7]))

@lru_cache(None)
def tails(area,top,n):
    if n==0: return ((),) if area==0 else ()
    return tuple((i,)+u for i in range((area+n-1)//n,min(top,area)+1)
                 for u in tails(area-i,i,n-1))
def inputs(w):
    return [(w,w,w)+u+(0,) for u in combinations_rows(w,4)]
def combinations_rows(w,k):
    if not k: return [()]
    return [(v,)+u for v in range(w+1) for u in combinations_rows(v,k-1)]
seeds=[]; avals=[]; tested=0
for u,v in [(2,2),(2,3),(3,2),(3,3)]:
    group=[]
    for l,m in product(inputs(u),inputs(v)):
        h=u+v-1
        for tl in tails(sum(l[3:])+sum(m[3:])+3,h,5):
            n=(h,)*3+tl
            if any(a>b or c>b for a,c,b in zip(l,m,n)): continue
            group.append((sum(l)+sum(m),l,m,n))
    # Compare only the cone forms that can cut the residual cell.
    # This dominance deletes certificates only on the specified cell.
    for _,l,m,n in sorted(group):
        y=yfor(l,m,n); a=np.maximum(lb,A@y)
        if any(np.all(b<=a) for b in avals): continue
        tested+=1
        ts=tableaux(l,m,n,4)
        if len(ts)<4: continue
        keep=[i for i,b in enumerate(avals) if not np.all(a<=b)]
        seeds=[seeds[i] for i in keep]+[(y,ts)]
        avals=[avals[i] for i in keep]+[a]
    print("seed widths",u,v,"candidate triples",len(group),"antichain",len(seeds),
          "LR queries",tested,"time",round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-start>125: break

# Check the ENTIRE infinite residual set for a point not covered by the
# antichain. Form name h_j = jth cone functional on the target B.
z=ct.CDLL(ctypes.util.find_library("z3"))
za=lambda n,r,*a:api(z,"Z3_"+n,r,*a)
cfg=za("mk_config",ptr)()
zc=za("mk_context",ptr,ptr)(cfg)
ev=za("eval_smtlib2_string",cs,ptr,cs)
def smt(cmd): return ev(zc,cmd.encode()).decode().strip()
def lin(h):
    terms=[]
    if h[0]: terms.append(str(h[0]))
    for a,s in zip(h[1:],names):
        if a: terms.append(s if a==1 else "(* %d %s)"%(a,s))
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
cmd=["(set-option :timeout 45000)"]+["(declare-const %s Int)"%s for s in names]
cmd+=["(define-fun h%d () Int %s)"%(i,lin(row)) for i,row in enumerate(H)]
cmd+=["(assert (>= %s 0))"%lin(row) for row in C]
# Cost is the number of constant intervals of at least two rows.
costterms=[]
for side in range(3):
    for i in range(7):
        for j in range(i+1,8):
            row=P[side,i]-P[side,j]
            if np.any(row):
                costterms.append("(ite (= %s 0) 1 0)"%lin(row))
assert len(costterms)==3*(28-3)
cmd+=["(assert (<= (+ "+" ".join(costterms)+") 4))"]
def clause(a):
    al=["(< h%d %d)"%(i,a[i]) for i in np.flatnonzero(a>lb)]
    return "(assert "+("false" if not al else "(or "+" ".join(al)+")")+")"
cmd.extend(clause(a) for a in avals)
print("antichain/4-tableau SHA256",hashlib.sha256(repr(seeds).encode()).hexdigest(),
      "clause widths",dict(Counter(int((a>lb).sum()) for a in avals)),flush=True)
assert smt("\n".join(cmd))==""
result=smt("(check-sat)")
print("uncovered exact status",result,"seconds",round(time.monotonic()-start,2),flush=True)
if result=="sat":
    vals=smt("(get-value ("+" ".join(names)+"))")
    y=tuple(map(int,re.findall(r"\(x\d+ (\d+)\)",vals)))
    assert len(y)==N
    b=boundary(y,1)
    print("uncovered boundary",b,"coordinates",y,"first four",tableaux(*b,4),flush=True)
elif result=="unknown":
    print(smt("(get-info :reason-unknown)"),flush=True)
```
