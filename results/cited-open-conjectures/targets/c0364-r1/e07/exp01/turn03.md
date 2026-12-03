```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import ctypes as C
from ctypes.util import find_library
import hashlib, math, multiprocessing as mp, time
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={v:i for i,v in enumerate(V)}
inside=[ix[(i,j)] for i,j in V if min(i,j,8-i-j)>0]
edges={}
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges.setdefault(tuple(sorted((ix[p],ix[q]))),[]).append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R=np.zeros((84,45),dtype=np.int64)
for s,(a,b,c,d) in enumerate(rh): R[s,[a,b,c,d]]=[1,1,-1,-1]
paths=[[(i,0) for i in range(9)],[(8-j,j) for j in range(9)],[(0,8-j) for j in range(9)]]
D=np.zeros((3,8,45),dtype=np.int64)
for t,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[t,i,[ix[p],ix[q]]]=[-1,1]
bits={m:[i for i in range(8) if m>>i&1] for m in range(256)}
rv={m:int(f"{m:08b}"[::-1],2) for m in bits}
part={m:tuple(reversed([p-t for t,p in enumerate(bits[m])])) for m in bits}
def canon(f):
    return min(tuple(sorted(f)),tuple(sorted(255^rv[m] for m in f)),
               key=lambda v:(v[0].bit_count(),v))
@lru_cache(None)
def lr(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; u=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; tab[i,j]=v
            total+=go(t+1)
            u[v]-=1; del tab[i,j]
            if total>=2: return 2
        return total
    return go(0)
F=[]
for r in range(1,8):
    ms=[m for m in bits if len(bits[m])==r]
    groups={}
    for m in ms: groups.setdefault(sum(part[m]),[]).append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups.get(sum(part[i])+sum(part[j]),()):
                if lr(part[i],part[j],part[k])==1:
                    F.append((i,j,rv[k]))
                    if i!=j: F.append((j,i,rv[k]))
rep=sorted(set(map(canon,F)))
assert len(F)==8499 and len(rep)==781
H1=[[D[s,bits[m]].sum(axis=0) for m in bits] for s in range(3)]
H={f:sum(H1[s][m] for s,m in enumerate(f)) for f in F}

# No external or previous-turn files. Work on the unbounded (2,2,2,2)^3
# support; its dihedral and side-permutation images coincide with itself.
bn=[f"b{i}" for i in range(9)]+["t"]; bt="["+",".join(bn)+"]"
weights=np.tile([2,4,6],3)
trace=np.r_[-weights,8]
B=np.zeros((45,10),dtype=np.int64)
for s,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])):
        step=np.zeros(10,dtype=np.int64)
        step[3*s:3*s+3]=[i<k for k in (2,4,6)]; step[9]=-int(s==2)
        nxt=B[ix[p]]+step
        if q==(0,0): assert np.array_equal(nxt,-trace)
        else: B[ix[q]]=nxt
raw={f:h@B for f,h in H.items()}
eff={f:8*a[:9]+a[9]*weights for f,a in raw.items()}
def primitive(a):
    g=math.gcd(*map(int,a))
    assert g>0
    return tuple(map(int,a//g))
norm=np.array(sorted({primitive(v) for v in eff.values()},key=lambda a:(sum(a),a)),dtype=np.int64)
keep=[]
for a in norm:
    if not keep or not np.any(np.all(np.asarray(keep)<=a,axis=1)): keep.append(a)

I=C.CDLL(find_library("isl")); libc=C.CDLL(None); P=C.c_void_p
def bind(name,ret,*args):
    v=getattr(I,"isl_"+name); v.restype=ret; v.argtypes=list(args); return v
ctxnew=bind("ctx_alloc",P)
sr=bind("set_read_from_str",P,P,C.c_char_p); mr=bind("map_read_from_str",P,P,C.c_char_p)
sc=bind("set_copy",P,P); mc=bind("map_copy",P,P)
su=bind("set_union",P,P,P); si=bind("set_intersect",P,P,P); ss=bind("set_subtract",P,P,P)
co=bind("set_coalesce",P,P); red=bind("set_remove_redundancies",P,P)
sf=bind("set_free",P,P); mf=bind("map_free",P,P); emp=bind("set_is_empty",C.c_int,P)
md=bind("map_domain",P,P); rest=bind("map_intersect_domain",P,P,P)
lm=bind("map_lexmin",P,P); ms=bind("map_subtract",P,P,P)
st=bind("set_to_str",P,P); sample=bind("set_sample_point",P,P)
pt=bind("point_to_str",P,P); pf=bind("point_free",P,P)
libc.free.argtypes=[P]
def txt(p,fn=st):
    a=fn(p); assert a
    z=C.string_at(a).decode(); libc.free(a); return z
def empty(p):
    assert p
    v=emp(p); assert v in (0,1); return v==1
def lin(a,vs):
    return ("".join(("-" if x<0 else "+")+("" if abs(x)==1 else str(abs(int(x)))+"*")+v
                    for x,v in zip(a,vs) if x).lstrip("+") or "0")
ctx=ctxnew()
def read(condition):
    p=sr(ctx,("{ "+bt+" : "+condition+" }").encode()); assert p; return p
base=red(read(" and ".join([lin(trace,bn)+"=0"]+[v+">=1" for v in bn[:9]]+
                           [lin(a,bn[:9])+">=1" for a in keep])))
assert not empty(base)
allrows=np.unique(np.array(list(eff.values())),axis=0)
domains={}
why=Counter()
for f in rep:
    # A strictly smaller integer Horn slack precludes slack one.
    a=eff[f]; w=allrows[np.all(allrows<=a,axis=1)]
    if np.any(w<a):
        why["smaller integer slack"]+=1; continue
    p=si(sc(base),read(lin(raw[f],bn)+"=1"))
    if empty(p): why["empty integer domain"]+=1
    else:
        p=red(p); domains[f]=txt(p)
    sf(p)
print("Rebuilt catalog:",len(F),len(rep),"; paired support strict normals:",
      len(norm),"undominated:",len(keep),flush=True)
print("Exact minimizing-domain screen:",dict(why),"nonempty by rank:",
      dict(sorted(Counter(f[0].bit_count() for f in domains).items())),
      "elapsed",round(time.monotonic()-start,1),flush=True)

pairs={tuple(R[i]+R[j]):(i,j) for i,j in combinations(range(84),2)}
forced=set()
for side in range(3):
    for i in (0,2,4,6):
        a=D[side,i]-D[side,i+1]
        u,v=pairs[tuple(a)]; assert np.array_equal(R[u]+R[v],a)
        forced.update((u,v))
def certsupport(f):
    r=f[0].bit_count()
    obj=np.random.default_rng(sum(m<<(8*t) for t,m in enumerate(f))).random(84)
    def chk(x):
        if x is None: return
        S=tuple(np.flatnonzero(x>.5))
        if len(S)==r*(8-r) and np.array_equal(R[list(S)].sum(axis=0),H[f]): return S
    S=chk(linprog(obj,A_eq=R.T,b_eq=H[f],bounds=(0,1),method="highs").x)
    if S is None:
        S=chk(milp(obj,integrality=np.ones(84),bounds=Bounds(0,1),
                   constraints=LinearConstraint(R.T,H[f],H[f])).x)
    assert S is not None
    return S
L0=np.column_stack((R[:,inside],R@B,np.zeros(84,dtype=np.int64)))
def chart(S,s):
    if s in forced: return
    ids=sorted(set(S)|forced)
    A=L0[ids].copy(); A[ids.index(s),-1]=-1
    L=L0.copy(); avail=set(range(21)); k=0
    while k<len(A):
        opts=[(np.count_nonzero(A[k:,q])*np.count_nonzero(A[t,:21]),q,t)
              for q in avail for t in range(k,len(A)) if abs(A[t,q])==1]
        if not opts: break
        _,q,t=min(opts); A[[k,t]]=A[[t,k]]; A[k]*=A[k,q]
        col=A[:,q].copy(); col[k]=0
        A-=col[:,None]*A[k]; L-=L[:,q,None].copy()*A[k]
        avail.remove(q); k+=1
    cols=sorted(avail)+list(range(21,32))
    E=np.unique(A[k:,cols],axis=0); L=np.unique(L[:,cols],axis=0)
    if any(not np.any(a[:-1]) and a[-1]!=0 for a in E): return
    return len(avail),E,L
def atom(a,names,op): return lin(a[:-1],names)+op+str(-int(a[-1]))
def solve(f,S,conn):
    global ctx
    ctx=ctxnew(); dom=sr(ctx,domains[f].encode()); zero=read("0=1")
    levels=[sc(dom)]+[sc(zero) for _ in range(4)]
    digest=hashlib.sha256(); dims=Counter(); classbounds=[]
    for s in S:
        c=chart(S,s)
        if c is None: continue
        d,E,L=c; dims[d]+=1
        xn=[f"x{i}" for i in range(d)]; names=xn+bn
        xt="["+",".join(xn)+"]"
        eq=[atom(a,names,"=") for a in E if np.any(a)]
        def relation(k=1):
            conditions=eq.copy()
            for a in L:
                if not np.any(a): continue
                a=a.copy()
                if k>1: a[-1]+=min(0,int(a[0]))*(k-1)
                conditions.append(atom(a,names,">="))
            m=mr(ctx,("{ "+bt+" -> "+xt+" : "+(" and ".join(conditions) or "0=0")+" }").encode())
            assert m
            return rest(m,sc(dom))
        sets=[]
        if d==0 or (d==1 and not np.any(E[:,:1])):
            for k in range(1,5): sets.append(sc(zero) if k>1 and d==0 else md(relation(k)))
        else:
            m=relation()
            for k in range(1,5):
                p=co(md(mc(m))); sets.append(p)
                if empty(p):
                    sets.extend(sc(zero) for _ in range(4-k)); break
                if k<4:
                    m=ms(m,lm(mc(m))); assert m
            mf(m)
        for k,p in enumerate(sets):
            digest.update((str((int(s),k+1))+":"+txt(p)+"\n").encode())
        classbounds.append((int(s),sum(not empty(p) for p in sets)))
        for k in range(4,0,-1):
            v=levels[k]
            for j in range(1,k+1):
                if not empty(sets[j-1]): v=su(v,si(sc(levels[k-j]),sc(sets[j-1])))
            levels[k]=co(v)
        for p in sets: sf(p)
    bad=ss(sc(dom),sc(levels[4])); three=ss(sc(levels[3]),sc(levels[4]))
    w=None
    if not empty(three):
        p=sample(sc(three)); w=txt(p,pt); pf(p)
    conn.send((f,dict(dims),classbounds,txt(bad),w,digest.hexdigest()))
    conn.close()

# Easy charts first; limit the time spent on a single difficult projection.
jobs=[]
for f in domains:
    S=certsupport(f)
    # The rank of the fixed-equation coefficient matrix is used ONLY to sort.
    ids=sorted(forced|set(S))
    score=21-np.linalg.matrix_rank(R[ids][:,inside])
    jobs.append((score,-f[0].bit_count(),f,S))
jobs.sort()
print("Projection jobs by chart dimension estimate:",dict(Counter(j[0] for j in jobs)),flush=True)
deadline=start+267
done=Counter(); timed=Counter(); overall=hashlib.sha256(); example=None
for score,_,f,S in jobs:
    left=deadline-time.monotonic()
    if left<2: break
    a,b=mp.get_context("fork").Pipe(False)
    p=mp.get_context("fork").Process(target=solve,args=(f,S,b)); p.start(); b.close()
    if not a.poll(min(left,8)):
        p.terminate(); p.join(); a.close(); timed[score]+=1; continue
    try: result=a.recv()
    except EOFError:
        p.join(); raise RuntimeError(("projection worker failed",f,p.exitcode))
    a.close(); p.join()
    f,ds,cb,bad,w,digest=result
    q=sr(ctx,bad.encode()); allfour=empty(q); sf(q)
    done[(f[0].bit_count(),allfour)]+=1
    overall.update((str(f)+":"+digest+"\n").encode())
    if example is None or not allfour:
        example=(f,list(map(int,S)),ds,cb,bad,w,digest)
        print("Orbit certificate example (facet,S,dims,nonempty thresholds,lt4,sample3,digest):",
              example,flush=True)
    if w: break
print("Completed exact projections (rank, uniformly >=4):",dict(done),
      "timed out by dimension:",dict(timed),"not attempted:",len(jobs)-sum(done.values())-sum(timed.values()),
      "projection digest:",overall.hexdigest(),flush=True)
```
