```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
import ctypes as C, ctypes.util, multiprocessing as mp, time
import numpy as np

start=time.monotonic()

def lr(a,b,c,cap=2):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); n=0
    def visit(k):
        nonlocal n
        if k==len(cells): n+=1; return
        i,j=cells[k]; lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; grid[i][j]=t+1
            visit(k+1); used[t]-=1
            if n==cap: return
    visit(0); return n

H=[]; ids=[]; ranks=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    L={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k])!=1: continue
                l=tuple(9-x for x in k[::-1])
                for a,b in ([(i,j)] if i==j else [(i,j),(j,i)]):
                    H.append(L[a]+L[b]+L[l])
                    ids.append(tuple(sum(1<<(j-1) for j in t) for t in (a,b,l)))
                    ranks.append(r)
H=np.array(H,dtype=np.int32); ids=np.array(ids); ranks=np.array(ranks)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(k*(k-1)//2 for k in b) for b in B]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

isl=C.CDLL(ctypes.util.find_library("isl")); ptr=C.c_void_p
def fn(n,rest,*args):
    f=getattr(isl,"isl_"+n); f.restype=rest; f.argtypes=list(args); return f
newctx=fn("ctx_alloc",ptr)
read=fn("basic_set_read_from_str",ptr,ptr,C.c_char_p)
remove=fn("basic_set_remove_redundancies",ptr,ptr)
getlist=fn("basic_set_get_constraint_list",ptr,ptr)
ncon=fn("constraint_list_n_constraint",C.c_int,ptr)
getcon=fn("constraint_list_get_constraint",ptr,ptr,C.c_int)
coef=fn("constraint_get_coefficient_val",ptr,ptr,C.c_int,C.c_int)
num=fn("val_get_num_si",C.c_long,ptr)
eqp=fn("constraint_is_equality",C.c_int,ptr)
vertices=fn("basic_set_compute_vertices",ptr,ptr)
nverts=fn("vertices_get_n_vertices",C.c_int,ptr)
cbtype=C.CFUNCTYPE(C.c_int,ptr,ptr)
foreach=fn("vertices_foreach_vertex",C.c_int,ptr,cbtype,ptr)
expr=fn("vertex_get_expr",ptr,ptr)
aff=fn("multi_aff_get_aff",ptr,ptr,C.c_int)
const=fn("aff_get_constant_val",ptr,ptr)
vstr=fn("val_to_str",ptr,ptr)
free={k:fn(k+"_free",None,ptr) for k in
      ("ctx","basic_set","constraint","constraint_list","val","vertices","vertex","multi_aff","aff")}
libc=C.CDLL(None); libc.free.argtypes=[ptr]; libc.free.restype=None

def form(row,names):
    return " ".join(f"{int(a):+d}*{v}" for a,v in zip(row,names) if a).lstrip("+") or "0"
def parse(ctx,names,conds):
    s="{ rat: ["+",".join(names)+"] : "+" and ".join(conds)+" }"
    b=read(ctx,s.encode()); assert b,s[:400]
    return b
def getverts(bs,d):
    vs=vertices(bs); assert vs
    out=[]
    @cbtype
    def collect(v,_):
        m=expr(v); rr=[]
        for i in range(d):
            a=aff(m,i); t=const(a); s=vstr(t)
            rr.append(Fraction(C.string_at(s).decode()))
            libc.free(s); free["val"](t); free["aff"](a)
        out.append(tuple(rr)); free["multi_aff"](m); free["vertex"](v); return 0
    assert foreach(vs,collect,None)==0 and len(out)==nverts(vs)
    free["vertices"](vs)
    return out

ctx=newctx()
bs=parse(ctx,["u","v"],["u>=0","v>=0","2*u+3*v=1"])
assert set(getverts(bs,2))=={(Fraction(1,2),0),(0,Fraction(1,3))}
free["basic_set"](bs); free["ctx"](ctx)

def pack(z): return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")
def restricted(p):
    cols=np.array([7*k+j for k,m in enumerate(p) for j in range(7) if m>>j&1])
    F=H[:,cols]; keep=[]
    assert not np.any(~F.any(axis=1))
    for r in range(1,8):
        ix=np.flatnonzero(ranks==r); tables=[]
        for k in range(3):
            V=F[ix][:,cols//7==k]
            tables.append({s:(pack((V<=V[j]).all(axis=1)),pack((V==V[j]).all(axis=1)))
                           for s,j in zip(*np.unique(ids[ix,k],return_index=True))})
        for j,(a,b,c) in enumerate(ids[ix].tolist()):
            A,E=tables[0][a]; B,G=tables[1][b]; D,J=tables[2][c]
            eq=E&G&J
            if A&B&D==eq and (eq&-eq).bit_length()==j+1: keep.append(ix[j])
    U=np.vstack((F[keep],np.eye(len(cols),dtype=np.int32)))
    return cols,np.unique(U//np.gcd.reduce(abs(U),axis=1)[:,None],axis=0)

def max_independent_weight(G,w):
    # Greedy maximum-weight independent set in the row linear matroid.
    # Integer elimination only; this is an upper bound without triangulation.
    piv={}; total=0
    for i in np.argsort(-(G@w),kind="stable"):
        row=list(map(int,G[i]))
        for j,b in sorted(piv.items()):
            if row[j]:
                q=row[j]; z=b[j]
                row=[z*u-q*v for u,v in zip(row,b)]
                h=gcd(*row)
                if h: row=[u//h for u in row]
        j=next((k for k,u in enumerate(row) if u),None)
        if j is not None:
            piv[j]=row; total+=int(G[i]@w)
        if len(piv)==len(w): break
    assert len(piv)==len(w)
    return total

def pilot(p):
    ctx=newctx(); cols,U=restricted(p); d=len(cols)
    names=[f"x{i}" for i in range(d)]
    bs=remove(parse(ctx,names,[form(row,names)+">=0" for row in U]))
    L=getlist(bs); fac=[]
    for j in range(ncon(L)):
        c=getcon(L,j); assert not eqp(c)
        row=[]
        for i in range(d):
            v=coef(c,3,i); row.append(num(v)); free["val"](v)
        fac.append(row); free["constraint"](c)
    free["constraint_list"](L); free["basic_set"](bs)
    print("orbit",p,"exact irredundant facets",len(fac),flush=True)
    bs=parse(ctx,names,[form(row,names)+">=0" for row in fac]+["+".join(names)+"=1"])
    vs=getverts(bs,d); free["basic_set"](bs)
    w=cols%7+1; G=[]
    for x in vs:
        assert sum(x)==1 and min(x)>=0
        den=lcm(*(q.denominator for q in x))
        v=np.array([int(q*den) for q in x],dtype=np.int64)
        v//=gcd(*map(int,v))
        v*=8//gcd(8,int(w@v))
        assert not int(w@v)%8 and (H[:,cols]@v).min()>=0
        G.append(v)
    G=np.array(G); assert len(G)==len(set(map(tuple,G)))
    # Any strict boundary is a positive combination of independent primitive
    # closed rays. If ANY coefficient exceeds one, subtract that ray: the
    # combination has exactly the same support, so every formerly positive
    # gap and Horn slack remains positive; integrality gives strictness at t=1.
    # Thus EVERY degree-one generator fits the following finite bounds.
    bounds=[max_independent_weight(G,(cols//7==k).astype(int)) for k in range(3)]
    total=max_independent_weight(G,np.ones(d,dtype=int))
    print("COMPLETE closed rays",p,len(G),"primitive gap sum histogram",
          sorted(Counter(map(int,G.sum(axis=1))).items()),"individual side-width bounds",bounds,
          "total gap sum bound",total,"minimum width bound",min(min(bounds),total//3),flush=True)
    free["ctx"](ctx)

# Budget each native exact vertex enumeration independently. A terminated
# worker gives no ray list and no generator bound. These pilots are
# regenerated patterns, not inferred identities for the two missing orbits.
fork=mp.get_context("fork")
for p,seconds in [((21,42,42),35),((69,77,91),45),((35,78,107),45),((71,77,79),45),
                  ((20,43,106),30),((41,42,42),25)]:
    assert p in pats
    proc=fork.Process(target=pilot,args=(p,)); proc.start(); proc.join(seconds)
    if proc.is_alive():
        proc.terminate(); proc.join()
        print(p,"exact vertex computation incomplete at time limit",flush=True)
    else:
        assert proc.exitcode==0,(p,proc.exitcode)
print("elapsed",round(time.monotonic()-start,1))
```
