```python
from itertools import combinations as cb
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import gzip, json, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=time.monotonic()
dest=Path(mkdtemp(prefix="ap6-d17-disjoint-",dir="."))
print("artifacts",dest,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def adj(n,m):
    g=[0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m>>k&1: g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)

def nxg(g):
    G=nx.Graph(); G.add_nodes_from(range(len(g)))
    G.add_edges_from((i,j) for i,j in cb(range(len(g)),2) if g[i]>>j&1)
    return G

def dump(name,raw):
    (dest/name).write_bytes(gzip.compress(raw,compresslevel=1,mtime=0))
    return sha256(raw).hexdigest()

def rup(label,C,proof):
    proof=list(proof or [])
    if not proof or proof[-1].strip()!="0": proof.append("0")
    with Solver(name="g3",bootstrap_with=C) as v:
        adds=0
        for line in proof:
            if line.startswith("d "): continue
            z=list(map(int,line.split())); assert z.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in z]); assert not ok,(label,adds)
            v.add_clause(z); adds+=1
    raw=("\n".join(proof)+"\n").encode()
    dump(label+".drup.gz",raw)
    n=max((abs(v) for c in C for v in c),default=0)
    dim=("p cnf %d %d\n"%(n,len(C))+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    dump(label+".cnf.gz",dim)
    return adds

BMs=(690332722468341632,690332756827817856,1266793370056771200,
     2399619726634821440,690332756828080000)
base=[adj(12,m) for m in BMs]; graphs=list(map(nxg,base))
V=range(12); E=list(cb(V,2)); r={p:1+i for i,p in enumerate(E)}
C=[[-r[p] for p in cb(s,2)] for s in cb(V,3)]
for a,b,c,d,e,f in cb(V,6):
    C.append([r[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))])
# No cap needed: blue AP6 avoidance forces red degree <=5 in a
# triangle-free graph. Recheck exhaustion with the literal definitions.
catalogue=[]
with Solver(name="g4",bootstrap_with=C) as s:
    while s.solve():
        mod=set(s.get_model())
        z=sum(1<<k for k,p in enumerate(E) if r[p] in mod)
        catalogue.append(z)
        block=[-v if v in mod else v for v in r.values()]
        s.add_clause(block); C.append(block)
with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
    assert not s.solve()
    print("12-side definition-only catalogue",len(catalogue),
          "exhaustion additions",rup("catalogue",C,s.get_proof()),flush=True)
assert len(catalogue)==301

# If two disjoint triangle-free 12-sides T,U occur, the leftover vertex
# x has red neighbourhoods A in T and B in U. By hereditary density
# |A|>=36-e(T), |B|>=36-e(U), while |A|+|B|<=17. Enumerate every
# AP6-orderable one-vertex extension of either side in this range.
# redtruth[i] has one bit for each possible neighbourhood A containing i.
redtruth=[sum(1<<v for v in range(4096) if v>>i&1) for i in V]
fulltruth=(1<<4096)-1
bybase=[set() for _ in base]
for z in catalogue:
    g=adj(12,z); Q=nxg(g)
    for bi,G in enumerate(graphs):
        if z.bit_count()!=BMs[bi].bit_count(): continue
        iso=nx.algorithms.isomorphism.GraphMatcher(Q,G)
        if iso.is_isomorphic(): break
    else: raise AssertionError(z)
    p=iso.mapping
    good=0
    for pos in range(13):
        ok=fulltruth
        for u in cb(V,5):
            k=sum(i<pos for i in u)
            v=u[:k]+(-1,)+u[k:]
            a,b,c,d,e,f=v
            required=0
            for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)):
                if i==-1 or j==-1: required|=1<<max(i,j)
                elif g[i]>>j&1: break
            else:
                ls=tuple(bits(required))
                ok &= redtruth[ls[0]] if len(ls)==1 else (redtruth[ls[0]]|redtruth[ls[1]])
        good|=ok
    for a in bits(good):
        if 36-BMs[bi].bit_count()<=a.bit_count()<=10:
            bybase[bi].add(sum(1<<p[j] for j in bits(a)))
opts=[]
for i,G in enumerate(graphs):
    autos=[tuple(p[j] for j in V) for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    def canon(a):
        return min(sum(1<<p[j] for j in bits(a)) for p in autos)
    opts+= [(i,a) for a in sorted({canon(a) for a in bybase[i]})]
print("13-attachment options modulo isomorphism",sorted(Counter((i,a.bit_count()) for i,a in opts).items()),
      flush=True)

def alpha(g):
    f=[0]*4096
    for t in range(1,4096):
        u=t&(t-1); i=(u^t).bit_length()-1
        f[t]=max(f[u],1+f[u&~g[i]])
    return f
alphas=list(map(alpha,base))
# For each vertex i in T, its blue cut degree is exactly
# d_T(i)+1{i in A}-5+delta_i. Each red edge in T[A] must meet via
# cut-blue edges every red edge in U[B], or x completes a red K5.
# The sum of its two cut degrees is at least tau(U[B]).
@lru_cache(None)
def minslack(bi,a,tau):
    g=base[bi]
    initial=tuple(r.bit_count()+((a>>i)&1)-5 for i,r in enumerate(g))
    d=tuple(max(0,x) for x in initial)
    e=tuple((i,j) for i,j in cb(bits(a),2) if g[i]>>j&1)
    @lru_cache(None)
    def go(v):
        expense=sum(v)-sum(initial)
        if expense>5: return 6
        miss,i,j=max(((tau-v[i]-v[j],i,j) for i,j in e),default=(0,0,0))
        if miss<=0: return expense
        if expense+miss>5: return 6
        best=6
        for k in range(miss+1):
            w=list(v); w[i]+=k; w[j]+=miss-k
            best=min(best,go(tuple(w)))
        return best
    return go(d)

# The total deficit D=425-2e is 1,3,5. The two sides count the
# same number of cut-blue edges; this determines each side's total
# deficit exactly, once the two neighbourhoods of x are specified.
jobs=[]; stats=Counter()
for ix,(i,a) in enumerate(opts):
    t=a.bit_count(); et=BMs[i].bit_count(); ct=t-alphas[i][a]
    for j,b in opts[ix:]:
        u=b.bit_count(); eu=BMs[j].bit_count(); cu=u-alphas[j][b]
        dx=17-t-u
        if dx<0: continue
        for D in (1,3,5):
            if D<dx: continue
            stats["size-compatible"]+=1
            # 2et+t-60+dt = 2eu+u-60+du; dt+du=D-dx.
            twice=D-dx+2*(eu-et)+u-t
            if twice%2: continue
            dt=twice//2; du=D-dx-dt
            if dt<0 or du<0: continue
            if minslack(i,a,cu)>dt or minslack(j,b,ct)>du: continue
            jobs.append((i,a,j,b,dt,du,D)); stats["passed cover"]+=1
print("disjoint 12+12+1 cut sieve",dict(stats),
      "passing jobs by global deficit",dict(Counter(x[-1] for x in jobs)),flush=True)

def card(C,P,ls,k,exact=False):
    if k<0 or (exact and k>len(ls)): C.append([]); return
    if not exact and k>=len(ls): return
    if not ls: return
    C.extend((CardEnc.equals if exact else CardEnc.atmost)(
        lits=ls,bound=k,vpool=P,encoding=EncType.seqcounter).clauses)

def paircnf(job):
    i,a,j,b,dt,du,D=job
    g,h=base[i],base[j]; P=IDPool(); one=P.id(); C=[[one]]
    B=[[-one]*25 for _ in range(25)]
    def add(*ls):
        q=set(ls)
        if one in q or any(-x in q for x in q): return
        q.discard(-one); C.append(sorted(q,key=lambda x:(abs(x),x)))
    for off,G,v in ((0,g,a),(12,h,b)):
        for k,l in E:
            B[off+k][off+l]=B[off+l][off+k]=-one if G[k]>>l&1 else one
        for k in V: B[off+k][24]=B[24][off+k]=-one if v>>k&1 else one
    for k in V:
        for l in V: B[k][l+12]=B[l+12][k]=P.id()
    cross=[B[k][l+12] for k in V for l in V]
    nc=2*BMs[i].bit_count()+a.bit_count()-60+dt
    card(C,P,cross,nc,True)
    for off,G,v,dd,other in ((0,g,a,dt,12),(12,h,b,du,0)):
        for k in V:
            lo=G[k].bit_count()+((v>>k)&1)-5
            ls=[B[off+k][other+l] for l in V]
            card(C,P,[-x for x in ls],12-lo)
            card(C,P,ls,lo+dd)
    for k,l in cb(bits(a),2):
        if not g[k]>>l&1: continue
        for m,n in cb(bits(b),2):
            if h[m]>>n&1: add(B[k][12+m],B[k][12+n],B[l][12+m],B[l][12+n])
    return C,P,B,one,add

def order(C,P,B,one,add):
    n=len(B); V=range(n); lt=[[0]*n for _ in V]
    for i,j in cb(V,2): lt[i][j]=P.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        add(-lt[i][j],-lt[j][k],lt[i][k]); add(lt[i][j],lt[j][k],-lt[i][k])
    N=[tuple(j for j in V if i!=j and B[i][j]!=-one) for i in V]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=P.id(); S[i,j]=P.id()
            for k in N[i]:
                if k!=j:
                    add(-B[i][k],-lt[k][j],L[i,j])
                    add(-B[i][k],-lt[i][k],-lt[k][j],S[i,j])
    for i in V:
        for j in N[i]:
            F=P.id()
            for k in N[i]:
                if k!=j: add(-B[i][k],-lt[j][k],-L[k,i],F)
            for k in N[j]:
                if k!=i: add(-B[i][j],-lt[i][j],-F,-B[j][k],-lt[i][k],-S[k,j])
    return lt

status=Counter(); adds=Counter(); pending=[]; model=False
for ix,job in enumerate(jobs):
    if time.monotonic()-start>245:
        pending+=list(range(ix,len(jobs))); break
    C,P,B,one,add=paircnf(job)
    for stage in ("unordered","ordered"):
        if stage=="ordered": lt=order(C,P,B,one,add)
        with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
            s.conf_budget(5000 if stage=="unordered" else 20000)
            ans=s.solve_limited()
            if ans is False:
                adds[stage]+=rup("J%d_%s"%(ix,stage),C,s.get_proof())
                status[stage+" UNSAT"]+=1; break
            if stage=="unordered": continue
            if ans is None:
                pending.append(ix); status["unknown"]+=1; break
            m=set(s.get_model())
            o=sorted(range(25),key=lambda i:sum(lt[j][i] in m for j in range(25) if i!=j))
            red={p for p in cb(range(25),2) if B[o[p[0]]][o[p[1]]] not in m}
            deg=max(sum(i in p for p in red) for i in range(25))
            k5=sum(all(p in red for p in cb(u,2)) for u in cb(range(25),5))
            ap=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in cb(range(25),6))
            assert (deg,k5,ap)==(17,0,0) and len(red)==(425-job[-1])//2
            print("VERIFIED 0/53130, 0/177100",hex(sum(1<<k for k,p in enumerate(cb(range(25),2)) if p in red)),
                  "red edges",len(red),flush=True); model=True; break
    if model: break
print("disjoint results",dict(status),"checked additions",dict(adds),"pending",len(pending),pending[:30],
      "job manifest",dump("jobs.json.gz",json.dumps(jobs,separators=(",",":")).encode()),flush=True)

# Without any disjoint 12-sides, for each red edge uv of T its two
# X-blue rows have union at least TWO (otherwise a second 12-side).
# Examine all placements of the at-most-five global deficits in T.
# Record the smallest guaranteed sum on a red edge: if <=2 then an
# EXACT disjoint 11-side exists, the remaining graph having two vertices.
@lru_cache(None)
def weak(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+q for i in range(t+1) for q in weak(t-i,n-1))
census=Counter(); exceptional=[]
for i,g in enumerate(base):
    edges=[(u,v) for u,v in E if g[u]>>v&1]
    for d in range(6):
        for z in weak(d,12):
            q=[g[u].bit_count()-4+z[u] for u in V]
            if min(q)<0: continue
            k=min(q[u]+q[v] for u,v in edges)
            if k<2: continue
            census[i,d,k]+=1
            if k>2: exceptional.append((i,z,q,k))
print("no-disjoint-12 degree allocations by (base,total T deficit,minimum edge weight)",
      sorted(census.items()),"exceptions to 12+11+2",len(exceptional),exceptional[:5],flush=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
