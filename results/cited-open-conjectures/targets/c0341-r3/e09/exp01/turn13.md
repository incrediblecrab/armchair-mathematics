```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Classify short signed obstructions by their *forced profile closure*.
# For five units, process each surviving seed over ALL placements of the
# other units, not only the skeletons in which it was first discovered.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
fns=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
AUT=np.array([[ei(f[u],f[v]) for u,v in E] for f in fns])
def cycles(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path: continue
        q=path+[v]
        if len(q)>=3 and v in G[s] and q[1]<v: yield q
        if len(q)<7: yield from cycles(s,q)
Cs=[]; induced=[]
for s in range(12):
    for q in cycles(s,[s]):
        c=tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1])); Cs.append(c)
        if all(not G.has_edge(q[a],q[b]) for a in range(len(q))
               for b in range(a+2,len(q)) if (a,b)!=(0,len(q)-1)):
            induced.append(c)
def pats(n,t):
    out=set()
    for sep in it.combinations(range(1,t),n-1):
        a=(0,)+sep+(t,); ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in ls))
    return out
bad={n:set().union(*(pats(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,induced))}
tight={n:pats(n,9)-bad[n] for n in bad}
def eligible(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in bad[len(c)] for c in induced)
def seeds():
    seen=set(); out=[]
    for c in Cs:
        n=len(c)
        for r in range(3):
            if n-r>5: continue
            for J in it.combinations(range(n),r):
                for a in it.product(((1,0,1),(3,1,1),(2,0,2),(2,1,2)),repeat=r):
                    cost=sum(z[2] for z in a); odd=n-r+sum(z[1] for z in a)
                    if cost>2 or not odd%2 or 2*cost+odd<9: continue
                    p=bytearray(30)
                    for i in c: p[i]=4
                    for j,z in zip(J,a): p[c[j]]=z[0]
                    if bytes(p) in seen: continue
                    orb={row.tobytes() for row in np.frombuffer(p,dtype=np.uint8)[AUT]}
                    seen.update(orb); out.append(min(orb))
    return sorted(out)

U0=np.array([2*u for u,v in E]); V0=np.array([2*v for u,v in E])
def bounds(p):
    lo=np.array([x or 1 for x in p]); hi=np.array([x or 4 for x in p])
    while True:
        if sum(lo==4)>5 or sum(hi==4)<5: return
        if sum(lo==4)==5: hi=np.where(lo<4,np.minimum(3,hi),hi)
        if sum(hi==4)==5: lo=np.where(hi==4,4,lo)
        D=np.full((24,24),999,dtype=np.int16); np.fill_diagonal(D,0)
        for t in (0,1):
            for b,d in enumerate((2*hi,9-2*lo)):
                a=U0+t; c=V0+(t^b); D[a,c]=D[c,a]=d
        for k in range(24): D=np.minimum(D,D[:,k,None]+D[k,None,:])
        if np.min(D[::2,1::2].diagonal())<9: return
        l=np.maximum(lo,(9-D[U0,V0+1])//2)
        h=np.minimum(hi,D[U0,V0]//2)
        if np.any(l>h): return
        if np.array_equal(l,lo) and np.array_equal(h,hi):
            return lo,hi,np.maximum(0,3-D[::2,1::2]//2),np.minimum(3,D[::2,::2]//2)
        lo,hi=l,h
def orbit_key(lo,hi):
    return min(row.tobytes() for row in (5*lo+hi).astype(np.uint8)[AUT])

M=np.array([a for a in range(128) if a.bit_count()==3],dtype=np.uint8)
DD=np.array([[3-(a&b).bit_count() for b in range(128)] for a in range(128)],dtype=np.int8)
ratio={(l,h):sum(l<=3-(m&7).bit_count()<=h for m in M.tolist())/35
       for l in range(4) for h in range(l,4)}
nb=[sum(1<<v for v in G[u]) for u in range(12)]
# Filled boundaries and the available elimination transitions are fixed
# across seeds. Precompute them only once.
border={}
for done in range(4095):
    for u in range(12):
        if done>>u&1: continue
        active=1<<u; seen=0; b=0
        while active:
            a=active&-active; active-=a; v=a.bit_length()-1
            if seen&a: continue
            seen|=a; b|=nb[v]; active|=nb[v]&done&~seen
        border[done,u]=b&~done&~(1<<u)
vsOf=[[v for v in range(12) if a>>v&1] for a in range(4096)]
def bags(l,h):
    w=[0.0]*4096; choice=[0]*4096; estimates={}
    for done in range(4094,-1,-1):
        best=float("inf")
        for u in vsOf[4095^done]:
            b=border[done,u]|1<<u; a=estimates.get(b)
            if a is None:
                vs=vsOf[b]; a=35**len(vs)/5040
                for i,j in it.combinations(vs,2): a*=ratio[int(l[i,j]),int(h[i,j])]
                a=max(1.,a); estimates[b]=a
            z=a+w[done|1<<u]
            if z<best: best=z; choice[done]=u
        w[done]=best
    order=[]; B={}; done=0
    while done!=4095:
        u=choice[done]; order.append(u); B[u]=vsOf[border[done,u]]; done|=1<<u
    return order,B
def rows(vs,l,h):
    left=set(vs); order=[]; a=np.empty((1,0),dtype=np.uint8); eq=np.array([63],dtype=np.uint8)
    while left:
        def score(v):
            return (sum(1-ratio[int(l[v,w]),int(h[v,w])] for w in order),
                    sum(1-ratio[int(l[v,w]),int(h[v,w])] for w in left if w!=v),-v)
        u=max(left,key=score); blocks=[]; ties=[]
        pins=[(j,l[u,v],h[u,v]) for j,v in enumerate(order) if l[u,v] or h[u,v]<3]
        for b in M.tolist():
            keep=(eq&((~b)&(b>>1)&63))==0
            for j,lo,hi in pins:
                d=DD[b,a[:,j]]; keep&=(lo<=d)&(d<=hi)
            if np.any(keep):
                blocks.append(np.column_stack((a[keep],np.full(keep.sum(),b,dtype=np.uint8))))
                ties.append(eq[keep]&(~(b^(b>>1))&63))
        if not blocks: return order+[u]+sorted(left-{u}),np.empty((0,len(vs)),dtype=np.uint8)
        a=np.concatenate(blocks); eq=np.concatenate(ties)
        if len(a)>800000: raise OverflowError
        left.remove(u); order.append(u)
    return order,a
def key(a,js):
    assert len(js)<=8
    cols=np.zeros((len(a),7),dtype=np.uint8); bits=np.arange(7,dtype=np.uint8)
    for j in js: cols=(cols<<1)|((a[:,j,None]>>bits)&1)
    cols.sort(axis=1); out=np.zeros(len(a),dtype=np.int64)
    for c in cols.T: out=(out<<len(js))|c
    return out
def var(i,x): return 4*i+x
def base(s,lo,hi):
    n=120; dom=[tuple(range(int(a),int(b)+1)) for a,b in zip(lo,hi)]; add=s.add_clause
    for i,ds in enumerate(dom):
        vs=[var(i,x) for x in ds]; add(vs)
        for a,b in it.combinations(vs,2): add([-a,-b])
    un=[var(i,4) for i,ds in enumerate(dom) if ds[-1]==4 and len(ds)>1]
    nu=5-sum(ds==(4,) for ds in dom)
    if un:
        enc=CardEnc.equals(un,bound=nu,top_id=n,encoding=EncType.seqcounter)
        n=max(n,enc.nv)
        for cl in enc.clauses: add(cl)
    why=[[] for i in E]
    for c in induced:
        for ps,t in ((bad[len(c)],False),(tight[len(c)],True)):
            for q in sorted(ps):
                if any(x not in dom[i] for i,x in zip(c,q)): continue
                vs=[var(i,x) for i,x in zip(c,q) if len(dom[i])>1]
                if not t: add([-v for v in vs]); continue
                mid=[i for i,x in zip(c,q) if x in (2,3)]
                if mid:
                    n+=1
                    for v in vs: add([-n,v])
                    for i in mid: why[i].append(n)
    for i,ds in enumerate(dom):
        if any(x in (2,3) for x in ds): add([var(i,x) for x in ds if x in (1,4)]+why[i])
    fits={}
    for i,ds in enumerate(dom):
        for d in range(4):
            allowed=[var(i,x) for x in ds if x-1<=d<=x]
            if not allowed: fits[i,d]=None
            elif len(allowed)==len(ds): fits[i,d]=0
            elif len(allowed)==1: fits[i,d]=allowed[0]
            else:
                n+=1; fits[i,d]=n; add([-n]+allowed)
                for v in allowed: add([-v,n])
    return n,dom,fits
def compile_dp(s,n,fits,l,h):
    order,B=bags(l,h); kids={u:[] for u in order}
    for u in order:
        if B[u]: kids[min(B[u],key=order.index)].append(u)
    states={}; arcs=0
    for u in order:
        vs,a=rows([u]+B[u],l,h); col={v:i for i,v in enumerate(vs)}
        ks,inv=np.unique(key(a,[col[v] for v in B[u]]),return_inverse=True)
        par=inv+n+1; states[u]=(ks,n+1); n+=len(ks)
        if not B[u] and len(ks): s.add_clause([-int(par[0])])
        cols=[par.astype(np.int32)]; usable=np.ones(len(a),dtype=bool)
        for ch in kids[u]:
            k=key(a,[col[v] for v in B[ch]]); kk,f=states[ch]
            at=np.searchsorted(kk,k); found=at<len(kk)
            if len(kk): found&=kk[np.minimum(at,len(kk)-1)]==k
            usable&=found; cols.append((-f-at).astype(np.int32))
        for v in B[u]:
            i=ix.get(tuple(sorted((u,v))))
            if i is None: continue
            ds=DD[a[:,col[u]],a[:,col[v]]]
            lookup=np.array([-(fits[i,d] or 0) for d in range(4)],dtype=np.int32)
            for d in np.unique(ds):
                if fits[i,int(d)] is None: usable&=ds!=d
            z=lookup[ds]
            if np.any(z): cols.append(z)
        mat=np.unique(np.column_stack(cols)[usable],axis=0)
        for row in mat.tolist(): s.add_clause([x for x in row if x])
        arcs+=len(mat)
    return arcs
def csp(p):
    ms=M.tolist(); full=(1<<35)-1
    R={x:[sum(1<<j for j,b in enumerate(ms) if x-1<=3-(a&b).bit_count()<=x) for a in ms] for x in range(1,5)}
    adj=[[] for _ in range(12)]
    for (u,v),x in zip(E,p): adj[u].append((v,R[x])); adj[v].append((u,R[x]))
    def dfs(dom,left):
        if not left: return tuple(ms[b.bit_length()-1] for b in dom)
        u=min(left,key=lambda v:dom[v].bit_count()); cand=dom[u]
        while cand:
            b=cand&-cand; cand-=b; j=b.bit_length()-1; q=dom.copy(); q[u]=b
            for v,rs in adj[u]:
                q[v]&=rs[j]
                if not q[v]: break
            else:
                m=dfs(q,left-{u})
                if m is not None: return m
    dom=[full]*12; dom[0]=1
    return dfs(dom,set(range(12)))

start=time.monotonic(); se=seeds(); reps={}; counts=Counter()
for p in se:
    b=bounds(p)
    if b is None: counts["impossible_by_parity"]+=1; continue
    lo,hi,l,h=b; k=orbit_key(lo,hi)
    if k in reps: counts["equivalent_closure"]+=1; continue
    reps[k]=(p,b)
# A closed seed box covered by a larger seed box needs no second solver.
active=[]; boxes=[]
for p,b in sorted(reps.values(),key=lambda z:-int((z[1][1]-z[1][0]).sum())):
    lo,hi,l,h=b
    if any(np.any(np.all((lo>=ll)&(hi<=hh),axis=1)) for ll,hh in boxes):
        counts["subsumed_orbit"]+=1; continue
    boxes.append((lo[AUT],hi[AUT])); active.append((p,b))
print("five-unit obstruction seed orbits",len(se),"screen",dict(counts),
      "irredundant boxes by pinned units",dict(Counter(p.count(4) for p,b in active)),flush=True)
# Start with the hardest-to-pin three-unit obstructions; an incremental
# split on one additional unit is complete whenever the unsplit solve times out.
active.sort(key=lambda z:(z[0].count(4),z[0]))
stats=Counter(); finished=[]; pending=[]; failure=None
for si,(seed,(lo,hi,l,h)) in enumerate(active):
    if time.monotonic()-start>235: break
    with Solver(name="cadical195") as s:
        n,dom,fits=base(s,lo,hi)
        if not s.solve(): finished.append(si); stats["base_unsat"]+=1; continue
        try: arcs=compile_dp(s,n,fits,l,h)
        except OverflowError: pending.append(si); stats["row_cap"]+=1; continue
        stats["compiled_arcs"]+=arcs
        s.conf_budget(1800); r=s.solve_limited()
        if r is None:
            un=[i for i,d in enumerate(dom) if 4 in d and len(d)>1]
            need=5-sum(d==(4,) for d in dom); unresolved=False
            # Disjoint cases classified by first optional unit in edge order.
            for j,i in enumerate(un[:len(un)-need+1] if need else []):
                if time.monotonic()-start>240: unresolved=True; break
                ass=[-var(a,4) for a in un[:j]]+[var(i,4)]
                s.conf_budget(1100); rr=s.solve_limited(assumptions=ass)
                if rr is True: r=True; break
                if rr is None: unresolved=True
            else:
                if need and not unresolved: r=False
        if r is False: finished.append(si); stats["universal_unsat"]+=1
        elif r is None: pending.append(si); stats["conflict_limit"]+=1
        else:
            pos=set(s.get_model())
            p=tuple(next(x for x in ds if var(i,x) in pos) for i,ds in enumerate(dom))
            assert eligible(p) and p.count(4)==5 and csp(p) is None
            failure=(si,''.join(map(str,p))); break
    if si<10 or (si+1)%35==0:
        print("box",si,"done",si in finished,"pinned units",seed.count(4),
              "arcs",arcs,"elapsed",round(time.monotonic()-start,1),flush=True)
print("irredundant boxes",len(active),"fully excluded",len(finished),"visited unresolved",pending,
      "next index",si+1 if (si in finished or si in pending or failure) else si,
      "stats",dict(stats),"unscaled failure needing LP",failure,flush=True)
```
