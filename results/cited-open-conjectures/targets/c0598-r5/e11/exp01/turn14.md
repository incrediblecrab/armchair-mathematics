```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Test the remaining four-vertex prerequisite without using turn 13.
# Every universal vertex s of the old four-set can be the center, not
# just the original center. Every required winning private r at its
# vacancy can be the root. Apply the turn-12 switch restrictions for ALL
# these (s,r) in the same game, including to robber moves in reverse.
E=tuple(combinations(range(4),2)); Q=tuple(range(4))
vac=[tuple(h for h in Q if h!=j) for j in Q]
S={
7:[(1,6,12,5),(1,14,12,13)],
31:[(1,2,12,13),(1,6,12,13),(1,14,12,5),(1,14,12,13),
    (2,6,10,3),(2,12,10,11),(2,14,2,9),(2,14,2,11),(2,14,10,11)],
63:[(1,2,12,13),(1,6,8,13),(1,6,12,9),(1,6,12,13),(1,14,4,5),
    (1,14,4,9),(1,14,4,13),(1,14,12,5),(1,14,12,13)]}
def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x-=z
def rel(b,p):
    return sum(((b>>E.index(tuple(sorted((p[i],p[j])))))&1)<<t for t,(i,j) in enumerate(E))
def tr(m,p):
    return sum(((m>>p[k])&1)<<k for k in Q)
def add(A,m):
    return tuple(x|(((m>>i)&1)<<len(A)) for i,x in enumerate(A))+(m,)
def seed(b,f):
    A=tuple(sum(1<<j for j in Q if i!=j and b>>E.index(tuple(sorted((i,j))))&1) for i in Q)
    for i in Q:A=add(A,(1<<i)|sum(1<<(4+j) for j in range(i) if f>>E.index((j,i))&1))
    return A
def catalog(q):
    B={}
    for p in permutations(range(6)):
        if q==4 and abs(p[4]-p[5])!=1:continue
        k=sum(1<<t for t,(i,j) in enumerate(combinations(range(q),2)) if abs(p[i]-p[j])==1)
        ms=tuple(sum(1<<i for i in range(q) if abs(p[i]-p[j])==1) for j in range(q,6))
        B.setdefault(k,set()).add(ms)
    return B
cat={q:catalog(q) for q in (4,5)}
@lru_cache(None)
def subsets(n,q):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),q)]
def patterns(A,q):
    for I,es in subsets(len(A),q):
        k=sum(((A[i]>>j)&1)<<t for t,(i,j) in enumerate(es))
        if k in cat[q]:yield I,cat[q][k]
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(maxsize=13000)
def cube(n,I,m):
    a=(1<<(1<<n))-1
    for t,i in enumerate(I):a &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return a
@lru_cache(None)
def configs(n):
    cs=list(combinations_with_replacement(range(n),3))
    return cs,{c:i for i,c in enumerate(cs)}

class Run:
    def __init__(self,b,fs):
        self.b=b;aut=[p for p in permutations(Q) if rel(b,p)==b]
        self.orient={p[0]:p for p in aut}
        self.R={}
        for j,x,y,u in S[b]:
            for p in aut:
                if p[0]==0:self.R.setdefault((p.index(j),tr(x,p),tr(y,p)),set()).add(tr(u,p))
        i=1 if b==7 else 0
        self.F={f for f in range(64) if all(
            not all(g>>E.index(tuple(sorted((i,j))))&1 for j in Q if i!=j) or
            min(rel(g,q) for q in aut if q[i]==i) in fs for g in (rel(f,p) for p in aut))}
        self.nodes=Counter();self.leaves=Counter()
    def model(self,A,req):
        n=len(A);named=(1<<n)-1;cs,ix=configs(n)
        ok=((1<<(1<<n))-1)&~cube(n,Q,0)
        for I,B in patterns(A,5):
            for m, in B:ok&=~cube(n,I,m)
        xs=list(bits(ok))
        cv={m:1<<(n+k) for k,m in enumerate(xs)}
        def pack(s):return sum(cv[m] for m in bits(s))
        typ={m:ok for m in xs}
        for I,B in patterns(A,4):
            groups={}
            for x,y in B:groups[x]=groups.get(x,0)|cube(n,I,y)
            for x,bad in groups.items():
                if bad&ok:
                    for m in bits(cube(n,I,x)&ok):typ[m]&=~bad
        nb=[a|(1<<i)|pack(ok&coord(n,i)) for i,a in enumerate(A)]
        nb.extend(m|cv[m]|pack(typ[m]) for m in xs)
        full=(1<<len(nb))-1
        lists=[tuple(bits(a|(1<<i))) for i,a in enumerate(A)]
        mv=[tuple({ix[tuple(sorted(t))] for t in product(*(lists[i] for i in c))}) for c in cs]
        T=[full&~(nb[i]|nb[j]|nb[k]) for i,j,k in cs]
        fix=dict()
        for c,r in req:fix[ix[c]]=fix.get(ix[c],0)|(1<<r)
        vi=[ix[c] for c in vac]
        perms={};switch={};done=set()
        def install(s,r):
            p=self.orient[s];I=(r,p[1],p[2],p[3])
            # All usable vertices miss s and are outside the old Q and r.
            g={m:pack(ok&~coord(n,s)&cube(n,I,m))|sum(1<<h for h in range(4,n)
                if h!=r and not A[h]>>s&1 and sum(((A[h]>>v)&1)<<t for t,v in enumerate(I))==m)
                for m in range(2,16)}
            for j in (1,2,3):
                k=ix[tuple(sorted((p[j],s,r)))]
                assert k not in perms
                pp=[];sw=[]
                for y in range(2,16,2):
                    if y>>j&1 or not g[y]&T[k]:continue
                    bad=0
                    for x in range(2,16,2):
                        if not x>>j&1:continue
                        us=self.R.get((j,x,y),())
                        if not us:bad|=g[x]
                        destmask=sum(g[u] for u in us)
                        for h in bits(g[x]&named):
                            d=ix[tuple(sorted((s,p[j],h)))]
                            assert d in mv[k]
                            sw.append((g[y]&nb[h],d,destmask))
                    for h in bits(bad&named):T[k]&=~(g[y]&nb[h])
                    pp.append((g[y],full&~bad))
                perms[k]=pp;switch[k]=sw
        while True:
            if 0 in T or any(w&~T[d] for d,w in fix.items()):return False,"opening/required"
            for s in self.orient:
                for r in bits(fix.get(vi[s],0)):
                    if (s,r) not in done:install(s,r);done.add((s,r))
            old=tuple(T);oldfix=fix.copy()
            # If a mandatory winner forbids a type as its neighbor, the
            # whole type is absent if its mask explicitly sees that winner.
            forbidden=0
            for k,pp in perms.items():
                for g,P in pp:
                    for r in bits(fix.get(k,0)&g):forbidden|=nb[r]&~P
            if forbidden&named:return False,"named contact"
            if forbidden:T=[z&~forbidden for z in T]
            for j in Q:
                other=[h for h in Q if h!=j]
                for tup in product(*(bits(fix.get(vi[h],0)) for h in other)):
                    idx=dict(zip(other,tup))
                    k0=sum(1<<t for t,(a,b) in enumerate(E) if j not in (a,b) and A[idx[a]]>>idx[b]&1)
                    for mask in range(8):
                        f=k0|sum(1<<E.index(tuple(sorted((j,h)))) for l,h in enumerate(other) if mask>>l&1)
                        if f in self.F:continue
                        rm=T[vi[j]]
                        for l,h in enumerate(tup):rm&=nb[h] if mask>>l&1 else ~nb[h]
                        T[vi[j]]&=~rm
            cache={0:0};rc={}
            def reach(z):
                if z not in cache:
                    w=0
                    for r in bits(z):w|=nb[r]
                    cache[z]=w
                return cache[z]
            def back(d,z):
                if d not in perms:return reach(z)
                if (d,z) not in rc:
                    w=0
                    for g,P in perms[d]:w|=P&reach(z&g)
                    rc[d,z]=w
                return rc[d,z]
            ra=[back(d,z) for d,z in enumerate(T)]
            U=[]
            for k,(z,ds) in enumerate(zip(T,mv)):
                for d in ds:
                    z&=ra[d]
                    if not z:break
                if z and k in perms:
                    for g,P in perms[k]:
                        v=g&z
                        for d in ds:
                            if not v:break
                            if T[d]&~P:v&=back(d,T[d]&P)
                        z=(z&~g)|v
                    for aff,d,us in switch[k]:
                        if z&aff:z&=~aff|back(d,T[d]&us)
                U.append(z)
            T=U
            opts=[]
            def obligation(d,z):
                if not z:return False
                if not z&named:opts.append((z.bit_count(),d,z))
                elif not z&(z-1):fix[d]=fix.get(d,0)|z
                return True
            for d,z in enumerate(T):
                if not obligation(d,z):return False,"empty opening"
            for k,rs in list(fix.items()):
                for r in bits(rs):
                    if not T[k]>>r&1:return False,"required state"
                    for d in mv[k]:
                        z=T[d]&nb[r]
                        if k in perms:
                            for g,P in perms[k]:
                                if g>>r&1:z&=P
                        if d in perms:z&=sum(g for g,P in perms[d] if P>>r&1)
                        for aff,h,us in switch.get(k,()):
                            if d==h and aff>>r&1:z&=us
                        if not obligation(d,z):return False,"forced reply"
            if tuple(T)==old and fix==oldfix:break
        if not opts:return None,"no forced new vertex"
        _,d,z=min(opts)
        fixed=tuple((cs[k],r) for k,rs in fix.items() for r in bits(rs))
        return (fixed,cs[d],[xs[v-n] for v in bits(z)]),"split"
    def dfs(self,A,req,end):
        if time.monotonic()>end or len(A)>14:return True,("cutoff",len(A))
        self.nodes[len(A)]+=1
        br,why=self.model(A,req)
        if br is False:
            self.leaves[why]+=1;return False,None
        if not br:return True,why
        R,c,ms=br
        for m in ms:
            live,t=self.dfs(add(A,m),R+((c,len(A)),),end)
            if live:return True,(c,m,len(ms),t)
        return False,None

beg=time.monotonic()
for b,fs in [(7,[31]),(31,[63]),(63,[31,63])]:
    pool=set(fs)
    for f in fs:
        M=Run(b,pool)
        ok,trace=M.dfs(seed(b,f),tuple((vac[j],4+j) for j in Q),
                       min(beg+248,time.monotonic()+58))
        if not ok:pool.remove(f)
        print("old Q",b,"quartet",f,"closed",not ok,"nodes",dict(M.nodes),
              "leaves",dict(M.leaves),"first unclosed branch",trace,flush=True)
    print("unresolved prerequisite masks",b,sorted(pool),flush=True)
```
