```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import ctypes as C
from ctypes.util import find_library
import math, multiprocessing as mp, pickle, time
import numpy as np

work = Path("/home/runner/work/_temp/w/hive8defect_g3oos61n")
with (work / "catalog.pkl").open("rb") as fp:
    cat = pickle.load(fp)
V,R,D = cat["V"],cat["R"],cat["D"]
inside,outside,db = cat["inside"],cat["outside"],cat["db"]
ix = {v:i for i,v in enumerate(V)}
isl = C.CDLL(find_library("isl"))
libc = C.CDLL(None)
P = C.c_void_p
def bind(name, result, *args):
    fn = getattr(isl, "isl_"+name)
    fn.argtypes, fn.restype = list(args), result
    return fn
ctxnew = bind("ctx_alloc",P)
setread = bind("set_read_from_str",P,P,C.c_char_p)
mapread = bind("map_read_from_str",P,P,C.c_char_p)
domain = bind("map_domain",P,P)
lexmin = bind("map_lexmin",P,P)
mcopy = bind("map_copy",P,P)
msub = bind("map_subtract",P,P,P)
mrest = bind("map_intersect_domain",P,P,P)
mfree = bind("map_free",P,P)
scopy = bind("set_copy",P,P)
sfree = bind("set_free",P,P)
empty = bind("set_is_empty",C.c_int,P)
inter = bind("set_intersect",P,P,P)
union = bind("set_union",P,P,P)
minus = bind("set_subtract",P,P,P)
coal = bind("set_coalesce",P,P)
red = bind("set_remove_redundancies",P,P)
tostr = bind("set_to_str",P,P)
sample = bind("set_sample",P,P)
btostr = bind("basic_set_to_str",P,P)
bfree = bind("basic_set_free",P,P)
libc.free.argtypes = [P]
def text(p,fn=tostr):
    a=fn(p)
    assert a
    s=C.string_at(a).decode()
    libc.free(a)
    return s
def isempty(p):
    assert p
    v=empty(p)
    assert v in (0,1)
    return bool(v)
def lin(row,names):
    terms=[]
    for a,v in zip(row,names):
        a=int(a)
        if a:
            terms.append(("-" if a<0 else "+")+
                         ("" if abs(a)==1 else str(abs(a))+"*")+v)
    return ("".join(terms).lstrip("+") or "0")
def horn(f):
    return sum(D[t,[i for i in range(8) if m>>i&1]].sum(axis=0)
               for t,m in enumerate(f))

# A symmetry-invariant, unbounded test family: on each side the block
# lengths are (2,2,2,2). Costs (4,4,4); the nine positive gaps are independent
# except for the trace congruence. Do not prescribe any prefix deficits.
bn=["b"+str(i) for i in range(9)]+["t"]
bt="["+",".join(bn)+"]"
weights=np.tile([2,4,6],3)
trace=np.r_[-weights,8]
B=np.zeros((45,10),dtype=np.int64)
paths=[[(i,0) for i in range(9)],[(8-j,j) for j in range(9)],
       [(0,8-j) for j in range(9)]]
for side,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])):
        step=np.zeros(10,dtype=np.int64)
        for k,pos in enumerate((2,4,6)):
            step[3*side+k]=int(i<pos)
        step[9]=-int(side==2)
        nxt=B[ix[p]]+step
        if q==(0,0):
            assert np.array_equal(nxt,-trace)
        else:
            B[ix[q]]=nxt

raw={f:horn(f)@B for f in cat["facets"]}
def traceless(a):
    return a[:9]*8+a[9]*weights
def primitive(a):
    g=math.gcd(*map(int,a))
    return tuple(map(int,a//g)) if g else tuple(map(int,a))
norms={primitive(traceless(a)) for a in raw.values()}
assert (0,)*9 not in norms, "this whole support forces a proper Horn equality"
# Componentwise dominance here is exact since all nine gaps are positive.
keep=[]
for a in sorted(norms,key=lambda a:(sum(a),a)):
    if not any(all(x<=y for x,y in zip(b,a)) for b in keep):
        keep.append(a)
ctx=ctxnew()
def read(condition):
    p=setread(ctx,("{ "+bt+" : "+condition+" }").encode())
    assert p,condition
    return p
conds=[lin(trace,bn)+"=0"]+[v+">=1" for v in bn[:9]]
conds += [lin(a,bn[:9])+">=1" for a in keep]
base=red(read(" and ".join(conds)))
assert not isempty(base)
basetxt=text(base)
print("Paired-block domain: distinct restricted strict Horn normals",len(norms),
      "undominated",len(keep),"reduced domain bytes",len(basetxt),flush=True)

# For each zero gap find the exact two-rhombus nonnegative decomposition.
pairs={tuple(R[i]+R[j]):(i,j) for i,j in combinations(range(84),2)}
forced=set()
for side in range(3):
    for i in (0,2,4,6):
        a=D[side,i]-D[side,i+1]
        u,v=pairs[tuple(a)]
        assert np.array_equal(R[u]+R[v],a)
        forced.update((u,v))
forced=sorted(forced)

domains={}
for f in db:
    p=inter(scopy(base),read(lin(raw[f],bn)+"=1"))
    if not isempty(p):
        domains[f]=text(red(p))
    else:
        sfree(p)
with (work/"paired-domains.pkl").open("wb") as fp:
    pickle.dump((B,trace,keep,basetxt,forced,domains),fp)
print("All 781 minimizing-facet orbits screened without a gap bound.",
      "Nonempty by rank:",sorted(Counter(f[0].bit_count() for f in domains).items()),
      "excluded:",len(db)-len(domains),flush=True)

# Eliminate simultaneously the forced-zero and puzzle equations.
# Columns represent 21 integer interior heights, ten boundary parameters,
# and the constant 1. Only unit pivot substitutions are permitted.
def chart(S,s):
    if s in forced:
        return None
    ids=sorted(set(S)|set(forced))
    A=np.column_stack((R[ids][:,inside],R[ids]@B,
                       np.array([-int(v==s) for v in ids])))
    L=np.column_stack((R[:,inside],R@B,np.zeros(84,dtype=np.int64)))
    avail=set(range(21))
    k=0
    while k<len(A):
        candidates=[(np.count_nonzero(A[k:,q])*np.count_nonzero(A[t,:21]),q,t)
                    for q in avail for t in range(k,len(A)) if abs(A[t,q])==1]
        if not candidates:
            break
        _,q,t=min(candidates)
        A[[k,t]]=A[[t,k]]
        A[k]*=A[k,q]
        col=A[:,q].copy()
        col[k]=0
        A-=col[:,None]*A[k]
        L-=L[:,q,None].copy()*A[k]
        avail.remove(q)
        k+=1
    cols=sorted(avail)+list(range(21,32))
    E=A[k:,cols]
    L=L[:,cols]
    for e in E:
        if not np.any(e[:-1]) and e[-1]:
            return None
    return len(avail),np.unique(E,axis=0),np.unique(L,axis=0)

def atom(row,names,op):
    lhs=lin(row[:-1],names)
    return lhs+op+str(-int(row[-1]))

def solve_facet(f,filename):
    global ctx
    ctx=ctxnew()
    dom=setread(ctx,domains[f].encode())
    zero=read("0=1")
    S=db[f][0]
    charts=[]
    for s in S:
        c=chart(S,s)
        if c is not None:
            charts.append((c[0],s,c[1],c[2]))
    charts.sort(key=lambda c:(c[0],c[1]))
    projected={}
    for d,s,E,L in charts:
        xn=["x"+str(i) for i in range(d)]
        names=xn+bn
        xt="["+",".join(xn)+"]"
        eqs=[atom(a,names,"=") for a in E if np.any(a)]
        ineq=[a for a in L if np.any(a)]
        def relation(thickness=1):
            cs=eqs.copy()
            for a in ineq:
                v=a.copy()
                if thickness>1:
                    v[-1]+=min(0,int(v[0]))*(thickness-1)
                cs.append(atom(v,names,">="))
            st="{ "+bt+" -> "+xt+" : "+(" and ".join(cs) or "0=0")+" }"
            m=mapread(ctx,st.encode())
            assert m
            return mrest(m,scopy(dom))
        sets=[]
        if d==0 or (d==1 and not np.any(E[:,:1])):
            for k in range(1,5):
                p=scopy(zero) if d==0 and k>1 else domain(relation(k))
                sets.append(text(coal(p)))
        else:
            m=relation()
            for k in range(1,5):
                p=coal(domain(mcopy(m)))
                sets.append(text(p))
                if isempty(p):
                    sets.extend([text(zero)]*(4-k))
                    sfree(p)
                    break
                sfree(p)
                if k<4:
                    # Delete precisely the least remaining integer hive for
                    # each boundary, not the least point across all boundaries.
                    m=msub(m,lexmin(mcopy(m)))
                    assert m
            mfree(m)
        projected[s]=sets
    # Threshold convolution over disjoint defect classes.
    A=[scopy(dom)]+[scopy(zero) for _ in range(4)]
    for sets in projected.values():
        ps=[setread(ctx,st.encode()) for st in sets]
        for k in range(4,0,-1):
            v=A[k]
            for j in range(1,k+1):
                v=union(v,inter(scopy(A[k-j]),scopy(ps[j-1])))
            A[k]=coal(v)
        for p in ps:
            sfree(p)
    lt4=minus(scopy(dom),scopy(A[4]))
    eq3=minus(scopy(A[3]),scopy(A[4]))
    witness=None
    if not isempty(eq3):
        q=sample(scopy(eq3))
        witness=text(q,btostr)
        bfree(q)
    result=dict(f=f,domain=domains[f],charts=charts,projected=projected,
                cumulative=[text(v) for v in A],lt4=text(lt4),eq3=text(eq3),
                allfour=isempty(lt4),witness=witness)
    with filename.open("wb") as fp:
        pickle.dump(result,fp,protocol=5)

# Isolate expensive Presburger operations so a difficult orbit cannot erase
# the exact projections already obtained for other orbits.
out=work/"paired-projections"
out.mkdir(exist_ok=True)
faclist=sorted(domains,key=lambda f:(-f[0].bit_count(),f))
rankgroups=[[f for f in faclist if f[0].bit_count()==r] for r in (4,3,2,1)]
todo=[g[i] for i in range(max(map(len,rankgroups),default=0))
      for g in rankgroups if i<len(g)]
deadline=time.monotonic()+210
done=Counter()
timed=Counter()
sizes=Counter()
first=[]
for f in todo:
    if time.monotonic()>deadline-2:
        break
    file=out/("-".join(map(str,f))+".pkl")
    if not file.exists():
        p=mp.get_context("fork").Process(target=solve_facet,args=(f,file))
        p.start()
        p.join(min(9.0,deadline-time.monotonic()))
        if p.is_alive():
            p.terminate()
            p.join()
            timed[f[0].bit_count()]+=1
            continue
        if p.exitcode:
            print("worker failure",f,p.exitcode,flush=True)
            break
    with file.open("rb") as fp:
        res=pickle.load(fp)
    done[(f[0].bit_count(),res["allfour"])]+=1
    sizes.update(c[0] for c in res["charts"])
    if len(first)<4:
        first.append((f,len(res["charts"]),res["allfour"]))
    if res["witness"]:
        print("EXACTLY THREE, parameter witness:",f,res["witness"],flush=True)
        break
print("Completed projections (rank, every boundary has four):",dict(done))
print("Completed chart free dimensions:",dict(sizes),"first:",first)
print("Timed-out facets by rank (not exclusions):",dict(timed))
print("Retained exact parameter sets and projection inputs:",out,flush=True)
```
