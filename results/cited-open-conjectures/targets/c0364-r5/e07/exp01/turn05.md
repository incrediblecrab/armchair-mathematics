```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import ctypes as ct, ctypes.util, math, random, time
import numpy as np

start=time.monotonic()
def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return []
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*n for n in c]; used=[0]*len(b); out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j=cells[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            grid[i][j]=t+1; used[t]+=1
            visit(k+1)
            used[t]-=1
            if len(out)==cap: return
    visit(0)
    return out

H=[]; tri=[]; rank=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    C={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    mask={i:sum(1<<(j-1) for j in i) for i in S}
    by={}
    for i in S: by.setdefault(sum(P[i]),[]).append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by.get(sum(P[i])+sum(P[j]),()):
                if len(lr(P[i],P[j],P[k],2))!=1: continue
                l=tuple(9-x for x in k[::-1])
                for a,b in ([(i,j)] if i==j else [(i,j),(j,i)]):
                    tri.append((mask[a],mask[b],mask[l])); rank.append(r)
                    H.append(C[a]+C[b]+C[l])
H=np.array(H,dtype=np.int16); assert len(H)==8499
tri=np.array(tri); rank=np.array(rank)
D=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
P=[tuple((m>>j).bit_count() for j in range(8)) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in Counter(t).values()) for t in P]
sz=[sum(t) for t in P]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(p): return min(tuple(sorted(p)),tuple(sorted(rev[m] for m in p)))
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13 and p==canon(p)]
def triple(p):
    z=sum(sz[m] for m in p)
    if z%8: return None
    a,b,c=(P[m] for m in p)
    if z//8<c[0]: return None
    return a,b,tuple(z//8-x for x in c[::-1])
side=[D@H[:,7*k:7*k+7].T for k in range(3)]
four=np.zeros((128,128,128),dtype=bool)
for p in combinations_with_replacement(range(128),3):
    if p!=canon(p): continue
    a,b,c=p; tr=triple(p)
    if tr is not None and (side[0][a]+side[1][b]+side[2][c]).min()>=0 and len(lr(*tr))==4:
        for i,j,k in set(permutations(p))|set(permutations(rev[m] for m in p)): four[i,j,k]=True
sub=[np.array([j for j in range(128) if j&m==j]) for m in range(128)]

# Pareto pruning: h >= h' coordinatewise on designated gaps implies
# h is redundant for the CLOSED cone. Keep a representative of every tie.
from functools import lru_cache
def pack(arr): return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
@lru_cache(None)
def compares(r,k,m):
    T=tri[rank==r,k]; vals=H[rank==r,7*k:7*k+7][:,D[m]!=0]
    ret={}
    for z,ix in zip(*np.unique(T,return_index=True)):
        le=np.all(vals<=vals[ix],axis=1); eq=np.all(vals==vals[ix],axis=1)
        ret[int(z)]=(pack(le),pack(eq))
    return ret
def pareto(p):
    ans=[]
    for r in range(1,8):
        ix=np.flatnonzero(rank==r)
        U,V,W=[compares(r,k,m) for k,m in enumerate(p)]
        for j,(a,b,c) in enumerate(tri[ix].tolist()):
            A,E=U[a]; B,F=V[b]; C,G=W[c]
            small=A&B&C; equal=E&F&G
            if small==equal and (equal&-equal).bit_length()==j+1: ans.append(ix[j])
    return np.array(ans,dtype=int)

isl=ct.CDLL(ctypes.util.find_library("isl"))
ptr=ct.c_void_p
def func(n,ret,*args):
    f=getattr(isl,n); f.restype=ret; f.argtypes=list(args); return f
ctx=func("isl_ctx_alloc",ptr)()
read=func("isl_basic_set_read_from_str",ptr,ptr,ct.c_char_p)
remove=func("isl_basic_set_remove_redundancies",ptr,ptr)
getlist=func("isl_basic_set_get_constraint_list",ptr,ptr)
ncon=func("isl_constraint_list_n_constraint",ct.c_int,ptr)
get=func("isl_constraint_list_get_constraint",ptr,ptr,ct.c_int)
coef=func("isl_constraint_get_coefficient_val",ptr,ptr,ct.c_int,ct.c_int)
num=func("isl_val_get_num_si",ct.c_long,ptr)
eqp=func("isl_constraint_is_equality",ct.c_int,ptr)
free={k:func("isl_"+k+"_free",ptr,ptr) for k in ("basic_set","constraint","constraint_list","val")}
def facets(p):
    cols=np.flatnonzero(np.concatenate([D[m] for m in p]))
    I=pareto(p); d=len(cols)
    rows=H[I][:,cols].astype(int).tolist()+np.eye(d,dtype=int).tolist()
    rows={tuple(v//g for v in x) for x in rows if (g:=math.gcd(*x))}
    names=[f"x{i}" for i in range(d)]
    def form(row):
        return " ".join(f"{z:+}*{v}" for z,v in zip(row,names) if z).lstrip("+")
    s="{ ["+",".join(names)+"] : "+" and ".join(form(row)+">=0" for row in rows)+" }"
    bs=remove(read(ctx,s.encode()))
    assert bs
    L=getlist(bs); fac=[]; eql=[]
    for j in range(ncon(L)):
        c=get(L,j); rr=[]
        for i in range(d):
            v=coef(c,3,i); rr.append(num(v)); free["val"](v)
        (eql if eqp(c) else fac).append(rr)
        free["constraint"](c)
    free["constraint_list"](L); free["basic_set"](bs)
    return cols,len(I),np.array(fac,dtype=np.int32),eql

def check(p):
    a,b,c=p
    cols,n,R,eq=facets(p)
    zero=np.any(~H[:,cols].any(axis=1))
    if eq or zero: return (n,len(R),"infeasible")
    # Primitive height on the actual trace lattice. The image of
    # (weight,normal) on Z^d plus (8,0) has index gcd of its 2x2 minors.
    # Divide by gcd(8,weights) to get the gcd of normal(L).
    w=(cols%7+1).tolist()
    def height(row):
        return math.gcd(*(8*int(v) for v in row),
                        *(int(row[i])*w[j]-int(row[j])*w[i] for i,j in combinations(range(len(row)),2)))//math.gcd(8,*w)
    h=np.array([height(v) for v in R],dtype=np.int32)
    assert h.min()>=1
    A,B,C=map(sub.__getitem__,p)
    u,v,w0=np.nonzero(four[np.ix_(A,B,C)])
    u,v,w0=A[u],B[v],C[w0]
    x=np.concatenate((D[u],D[v],D[w0]),axis=1)[:,cols]
    valid=np.flatnonzero(np.all(x@R.T<=h,axis=1))
    if len(valid):
        j=valid[0]; g=tuple(map(int,(u[j],v[j],w0[j])))
        return n,len(R),"unconditional four",g
    return n,len(R),"no single binary witness"

rng=random.Random(1808)
picked=[(5,63,123),(4,127,127)]+rng.sample([p for p in pats if sum(m.bit_count() for m in p)>=12],32)
hist=Counter()
for p in picked:
    t=time.monotonic(); result=check(p); hist[result[2]]+=1
    print(p,result,"sec",round(time.monotonic()-t,3),flush=True)
print("exact sample",dict(hist),"elapsed",round(time.monotonic()-start,1))
```
