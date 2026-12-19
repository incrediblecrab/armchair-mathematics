```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from fractions import Fraction as Q
from math import comb
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import ITotalizer

# Use the smallest INTEGER failure threshold strictly above the actual
# expected cost, not the threshold at which the charge LP was normalized.
N=20
E=[(i,j) for i,j in combinations(range(N),2) if i//4!=j//4]
idx={e:k for k,e in enumerate(E)}
WF=(0,1,4,7,17,57,97,137,177)
WB=(0,0,3,7,18,29,87,145,203)
def finite(r):
    tab=[[comb(a,j)*comb(r-a,4-j) if j<=a and 4-j<=r-a else 0
          for j in range(5)] for a in range(r+1)]
    def con(p,q):
        s=[0]*(len(p)+len(q)-1)
        for i,v in enumerate(p):
            for j,u in enumerate(q): s[i+j]+=v*u
        return s
    best=-1; arg=None
    for a,b,c,d in combinations_with_replacement(range(r+1),4):
        if a+b+c+d!=2*r: continue
        p=con(con(tab[a],tab[b]),con(tab[c],tab[d]))
        z=sum(v*WF[abs(i-8)] for i,v in enumerate(p))
        if z>best: best=z; arg=(a,b,c,d)
    return Q(20*best,comb(r,4)**4),arg
means={r:finite(r)[0] for r in (14,15,16)}
means['bin']=Q(20*sum(comb(16,i)*WB[abs(i-8)] for i in range(17)),65536)
print("exact means",[(r,str(x),int(x)+1) for r,x in means.items()],flush=True)

def rows(h):
    return [(h,l,4-h-x-l,x) for x in range(5-h) for l in range(5-h-x)]
def templates(hall):
    for h in (range(1,5) if hall else (0,)):
        for f in (rows(h) if hall else (None,)):
            for rr in combinations_with_replacement(rows(0),4 if hall else 5):
                p=(f,)+rr if hall else rr
                x=sum(t[3] for t in p)
                if (x!=h-1 if hall else x>3): continue
                l,r=(sum(t[i] for t in p) for i in (1,2))
                if l>r or not hall and not l: continue
                if l==r:
                    q=tuple((a,c,b,d) for a,b,c,d in p)
                    key=lambda t:(t[3],t[1])
                    q=(q[0],)+tuple(sorted(q[1:],key=key)) if hall else tuple(sorted(q,key=key))
                    if p>q: continue
                yield p
def units(p):
    L=[]; R=[]
    for h,a,b,x in p:
        L.extend([1]*(h+a)+[0]*(b+x))
        R.extend([1]*h+[0]*a+[1]*b+[0]*x)
    u={}
    for k,(i,j) in enumerate(E):
        if L[i] and R[j]: u[k]=False
        if L[j] and R[i]:
            assert k not in u
            u[k]=True
    return u

# This integral flow is decreasingly minimal, so a single pricing call
# gives the minimum of both convex charges simultaneously.
def price(fix):
    d=[0]*20; adj=[0]*20
    for k,(i,j) in enumerate(E):
        v,w=(i,j) if fix.get(k,(j//4-i//4)%5 in (1,2)) else (j,i)
        d[v]+=1
        if k not in fix: adj[v]|=1<<w
    while True:
        improved=False
        for s in sorted(range(20),key=d.__getitem__,reverse=True):
            low=sum(1<<v for v in range(20) if d[v]+2<=d[s])
            if not low: break
            layers=[1<<s]; seen=layers[0]
            while True:
                z=layers[-1]; nx=0
                while z:
                    b=z&-z; z-=b; nx|=adj[b.bit_length()-1]
                nx &= ~seen
                if not nx or nx&low: break
                seen|=nx; layers.append(nx)
            if not nx: continue
            z=nx&low; t=(z&-z).bit_length()-1; v=t
            for z in reversed(layers):
                while z:
                    b=z&-z; z-=b; u=b.bit_length()-1
                    if adj[u]>>v&1: break
                else: raise AssertionError
                adj[u]^=1<<v; adj[v]|=1<<u; v=u
            assert v==s
            d[s]-=1; d[t]+=1; improved=True; break
        if not improved: return tuple(d)
def cost(d,w): return sum(w[abs(i-8)] for i in d)
H=[price(units(p)) for p in templates(True)]
C=[(p,price(units(p))) for p in templates(False)]
print("hall minima",min(cost(d,WF) for d in H),min(cost(d,WB) for d in H),flush=True)
cases={}
for r,m in means.items():
    w=WB if r=='bin' else WF
    cases[r]=sorted((cost(d,w),p) for p,d in C if cost(d,w)<=m)
    print("r",r,"uncovered",len(cases[r]),"by minimum cost",sorted(Counter(x for x,p in cases[r]).items()),flush=True)
    assert min(cost(d,w) for d in H)>m

def build(p,w,K):
    f=units(p); orig=len(f)
    # Condition individual edges by exact pricing, using within-cell
    # permutations. Entire edge orbits are fixed together.
    cell=[]
    for i,row in enumerate(p):
        for j,n in enumerate(row): cell.extend([(i,j)]*n)
    orbits={}
    for k,(i,j) in enumerate(E):
        if k not in f: orbits.setdefault((cell[i],cell[j]),[]).append(k)
    for ks in orbits.values():
        k=ks[0]
        for direction in (False,True):
            if cost(price(f|{k:direction}),w)>K:
                f.update((j,not direction) for j in ks)
                break
    assert cost(price(f),w)<=K
    P=IDPool(start_from=161)
    F=[[k+1 if val else -k-1] for k,val in sorted(f.items())]
    def arc(u,v):
        if u//4==v//4: return 0
        return idx[min(u,v),max(u,v)]+1 if u<v else -idx[v,u]-1
    # Unary degree rails for the two semidegrees. Use integer base costs
    # from forced edges and ignore degrees which can never be reached.
    increments=[]; baseline=0
    for u in range(20):
        free=[]; fixed=0
        for v in range(20):
            z=arc(u,v)
            if not z: continue
            if abs(z)-1 in f: fixed+=(z>0)==f[abs(z)-1]
            else: free.append(z)
        lo,hi=fixed,fixed+len(free)
        baseline+=w[max(lo-8,8-hi,0)]
        for lits,base in ((free,lo),([-z for z in free],16-hi)):
            if not lits: continue
            with ITotalizer(lits=lits,ubound=len(lits)-1,top_id=P.top) as tot:
                F.extend(tot.cnf.clauses); rails=list(tot.rhs); P.top=tot.top_id
            for t in range(1,9):
                j=8+t-base
                if 1<=j<=len(rails) and w[t]>w[t-1]:
                    increments.append((rails[j-1],w[t]-w[t-1]))
    lim=K-baseline
    assert lim>=0
    # One-way exact weighted threshold DP; rails may be set to their
    # least values, so no orientation satisfying the charge is lost.
    prev={}
    for lit,wt in sorted(increments,key=lambda q:-q[1]):
        vals=set(prev)|{min(wt,lim+1)}|{min(t+wt,lim+1) for t in prev}
        cur={t:P.id() for t in sorted(vals)}
        F.append([-lit,cur[min(wt,lim+1)]])
        for t,z in prev.items():
            F.extend(([-z,cur[t]],[-z,-lit,cur[min(t+wt,lim+1)]]))
        prev=cur
    if lim+1 in prev: F.append([-prev[lim+1]])
    return P,F,arc,orig,len(f)

def ham(out):
    from functools import lru_cache
    @lru_cache(None)
    def dfs(u,rem):
        if not rem: return () if out[u]&1 else None
        opts=out[u]&rem
        while opts:
            z=opts&-opts; opts-=z; v=z.bit_length()-1
            r=dfs(v,rem^z)
            if r is not None: return (v,)+r
        return None
    r=dfs(0,(1<<20)-2); dfs.cache_clear()
    return None if r is None else (0,)+r

# A blocker now rules out ALL cycles traversing four consecutive
# vertex blocks in ANY order, with ANY paths and ANY linking endpoints.
# The fifth block is the anchor 0. Only positive existence implications
# are needed since the terminal assertion forbids a completed cycle.
def block(path,P,arc):
    blocks=[path[1:6],path[6:11],path[11:16],path[16:20]]
    F=[]; hp={}
    for B in blocks:
        for q in permutations(B):
            edges=[arc(u,v) for u,v in zip(q,q[1:])]
            if 0 in edges: continue
            key=q[0],q[-1]
            if key not in hp: hp[key]=P.id()
            F.append([-z for z in edges]+[hp[key]])
    ends={0:{0:None}}
    for mask in range(15):
        if mask not in ends: continue
        for j,B in enumerate(blocks):
            if mask>>j&1: continue
            new=ends.setdefault(mask|(1<<j),{})
            for v in B:
                pre=P.id()
                for u,z in ends[mask].items():
                    e=arc(u,v)
                    if e: F.append(([-z] if z else [])+[-e,pre])
                for t in B:
                    if (v,t) in hp:
                        if t not in new: new[t]=P.id()
                        F.append([-pre,-hp[v,t],new[t]])
    for t,z in ends[15].items():
        e=arc(t,0)
        if e: F.append([-z,-e])
    return F

def run(p,w,K,seconds):
    P,F,arc,n0,n1=build(p,w,K)
    t0=monotonic(); paths=[]
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as sl:
        tm=Timer(seconds,sl.interrupt); tm.daemon=True; tm.start()
        try:
            while monotonic()<t0+seconds:
                ans=sl.solve_limited(expect_interrupt=True)
                if ans is None: break
                if not ans:
                    pr=sl.get_proof() or []
                    return ('UNSAT',n1-n0,len(paths),len(pr),sha256('\n'.join(pr).encode()).hexdigest()[:16],
                            tuple(''.join("0123456789abcdefghij"[v] for v in path) for path in paths))
                model=set(z for z in sl.get_model() if z>0)
                out=[0]*20
                for k,(i,j) in enumerate(E):
                    u,v=(i,j) if k+1 in model else (j,i)
                    out[u]|=1<<v
                d=tuple(x.bit_count() for x in out)
                assert cost(d,w)<=K
                path=ham(out)
                if path is None:
                    return ('LOCAL NONHAMILTONIAN',cost(d,w),d,hex(sum(1<<k for k in range(160) if k+1 in model)))
                assert path not in paths
                paths.append(path)
                sl.append_formula(block(path,P,arc))
        finally: tm.cancel()
    return ('timeout',n1-n0,len(paths))

start=monotonic()
for r,limit,maxcases in [(14,6,25),('bin',5,9)]:
    w=WB if r=='bin' else WF; K=int(means[r])
    # Start with cheap orientations that are closest to the flow minimum:
    # these have the fewest genuine degrees of freedom after conditioning.
    tally=Counter()
    for mn,p in sorted(cases[r],key=lambda t:(-t[0],t[1]))[:maxcases]:
        if monotonic()-start>232: break
        ans=run(p,w,K,limit)
        tally[ans[0]]+=1
        print("r",r,"K",K,"min",mn,"template",p,"result",ans if ans[0]!='UNSAT' or len(ans[-1])<=5 else ans[:-1],flush=True)
        if ans[0]=='LOCAL NONHAMILTONIAN': break
    print("tested",r,dict(tally),"of",len(cases[r]),flush=True)
```
