```python
from itertools import product, combinations, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver

H=(1,2,4,8)
T=tuple(s for s in range(1,16) if s.bit_count()<=2)
def typ(s,t,a,b):
    u,v=sorted((s.bit_count(),t.bit_count()))
    return u,v,(s&t).bit_count(),int(a),int(b)
keys=sorted({typ(s,t,a,b) for s,t,a,b in product(T,T,range(2),range(2))
             if not(s==t and a and b)})
assert len(keys)==26
K={k:1<<i for i,k in enumerate(keys)}
F=1<<26
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z
@lru_cache(None)
def refine(p,s):
    return tuple(sorted(y for x in p for y in (x&s,x&~s) if y))
def parts(n,cap):
    out=[()]
    for _ in range(n):
        out=[p+(a,) for p in out for a in range(min(cap,max(p,default=-1)+2))]
    return out
def clause(c):
    return [-i-1 for i in bits(c[0])]+[i+1 for i in bits(c[1])]

class Grid:
    def __init__(self,A,B):
        self.A,self.B=A,B
        self.v=[(h,-1,-1) for h in H]+list(product(T,range(A),range(B)))
        self.n=len(self.v); self.all=(1<<self.n)-1
        self.idx={x:i for i,x in enumerate(self.v)}
        self.fix=[]; self.rel=[]; self.tabs=[]; self.active=0; self.layer=[0]*3
        for i,(s,a,b) in enumerate(self.v):
            self.layer[0 if a<0 else s.bit_count()]|=1<<i
            f=0; row=[]; raw=[0]*26
            for j,(t,c,d) in enumerate(self.v):
                z=0
                if i!=j:
                    if a<0 or c<0:
                        if a==c==-1 or s&t: f|=1<<j
                    else:
                        z=K[typ(s,t,a==c,b==d)]
                        raw[z.bit_length()-1]|=1<<j
                        self.active|=z
                row.append(z)
            self.fix.append(f); self.rel.append(row)
            tabs=[]
            for j in range(0,26,6):
                tab=[0]
                for x in raw[j:j+6]: tab += [y|x for y in tab]
                tabs.append(tab)
            self.tabs.append(tabs)
        self.repcache={}
    def reps(self,p,na,nb):
        key=(p,na,nb)
        if key not in self.repcache:
            seen=set(); out=0
            for i,(s,a,b) in enumerate(self.v):
                if a>na or b>nb: continue
                q=tuple((s&z).bit_count() for z in p),a,b
                if q not in seen: seen.add(q); out|=1<<i
            self.repcache[key]=out
        return self.repcache[key]
    def adj(self,m):
        a,b,c,d,e=[(m>>i)&63 for i in range(0,26,6)]
        return [f|t[0][a]|t[1][b]|t[2][c]|t[3][d]|t[4][e] for f,t in zip(self.fix,self.tabs)]
    def path(self,N,zone):
        def rec(P,avail,opts,part,na,nb):
            if not opts: return None
            if len(P)==5: return P+((opts&-opts).bit_length()-1,)
            for i in bits(opts & self.reps(part,na,nb)):
                nx=avail&N[i]
                if nx:
                    s,a,b=self.v[i]
                    q=rec(P+(i,),avail&~(N[i]|(1<<i)),nx,refine(part,s),max(na,a+1),max(nb,b+1))
                    if q is not None: return q
        return rec((),zone,zone,(15,),0,0)
    def cube(self,P):
        y=n=0
        for j in range(1,6):
            for i in range(j):
                z=self.rel[P[i]][P[j]]
                if i+1==j: y|=z
                else: n|=z
        return None if y&n else (y,n)
    def triples(self):
        ans=set()
        def gen(P,part,na,nb):
            if len(P)==3:
                if min(P)<4 or (self.v[P[0]][0]|self.v[P[1]][0]|self.v[P[2]][0])==15:
                    ans.add(tuple(sorted(P)))
                return
            for i in bits(self.reps(part,na,nb)):
                if i in P: continue
                s,a,b=self.v[i]
                gen(P+(i,),refine(part,s),max(na,a+1),max(nb,b+1))
        gen((),(15,),0,0)
        return sorted(ans)
    def survivors(self):
        clauses=set(); tri=self.triples()
        pa,pb=parts(4,self.A),parts(4,self.B)
        for j in range(3):
            ts=[[s for s in T if bool(s&1)==(abs(i-j)==1) and bool(s&2)==(abs(i-j-1)==1)]
                for i in range(6) if i not in (j,j+1)]
            for ss in product(*ts):
                for aa,bb in product(pa,pb):
                    vs=[self.idx[x] for x in zip(ss,aa,bb)]
                    if len(set(vs))==4:
                        c=self.cube(vs[:j]+[0,1]+vs[j:])
                        if c is not None: clauses.add(c)
        for z in (1,2):
            ks=[i for i,k in enumerate(keys) if k[0]==k[1]==z and self.active>>i&1]
            local=set()
            for u in range(1<<len(ks)):
                m=sum(1<<i for j,i in enumerate(ks) if u>>j&1)
                if any(m&y==y and not(m&n) for y,n in local): continue
                p=self.path(self.adj(m),self.layer[0]|self.layer[z])
                if p: local.add(self.cube(p))
            clauses.update(local)
        good=[]
        with Solver(name='g4') as so:
            so.add_clause([26,-26])
            for i in bits((F-1)^self.active): so.add_clause([-i-1])
            for c in sorted(clauses): so.add_clause(clause(c))
            while so.solve():
                m=sum(1<<(i-1) for i in so.get_model() if 1<=i<=26)
                N=self.adj(m); cl=[x|1<<i for i,x in enumerate(N)]
                for a,b,c in tri:
                    if cl[a]|cl[b]|cl[c]!=self.all: continue
                    missing=self.all&~(self.fix[a]|self.fix[b]|self.fix[c]|1<<a|1<<b|1<<c)
                    req={(self.rel[a][i]|self.rel[b][i]|self.rel[c][i])&m for i in bits(missing)}
                    assert 0 not in req
                    y=m
                    for i in bits(m):
                        t=y^(1<<i)
                        if all(t&v for v in req): y=t
                    so.add_clause(clause((y,0)))
                    break
                else:
                    p=self.path(N,self.all)
                    if p:
                        c=self.cube(p)
                        assert c and m&c[0]==c[0] and not(m&c[1])
                        so.add_clause(clause(c))
                    else:
                        good.append(m); so.add_clause(clause((m,self.active^m)))
        return sorted(good)

# Each restricted cop triple consists of three distinct hubs, or two
# distinct hubs and one exterior. The last capturing move is unrestricted.
perms=[[sum(p[i] for i in range(4) if s>>i&1) for s in range(16)] for p in permutations(H)]
@lru_cache(None)
def torbit(h,s,t):
    return min((p[h],p[s],p[t]) for p in perms)
class Stages:
    def __init__(self,A,B):
        g=self.g=Grid(A,B); v=g.v
        hh=[sum(p) for p in combinations(H,2)]
        trips=[(15^h,-1) for h in H]+list(product(hh,range(4,g.n)))
        @lru_cache(None)
        def state(h,e,r):
            t,c,d=v[r]
            s,a,b=v[e] if e>=0 else (0,-2,-2)
            return torbit(h,s,t),r<4,a==c,b==d
        ids={}; reps=[]
        for h,e in trips:
            if e>=0 and v[e][1:]!=(0,0): continue
            for r in range(g.n):
                k=state(h,e,r)
                if k not in ids: ids[k]=len(ids); reps.append((h,e,r))
        self.start=ids[state(7,-1,g.idx[8,0,0])]
        def closed(i,j):
            return F if i==j or g.fix[i]>>j&1 else g.rel[i][j]
        self.C=[]; self.R=[]; self.cap=[]
        for h,e,r in reps:
            self.cap.append(F if r<4 or v[r][0]&h else closed(e,r) if e>=0 else 0)
            rc=defaultdict(int); cc=defaultdict(int)
            for x in range(g.n):
                z=closed(r,x)
                if z: rc[ids[state(h,e,x)]]|=z
            for h2,e2 in trips:
                if e<0 and e2<0: z=F
                elif e<0: z=F if h&v[e2][0] else 0
                elif e2<0: z=F if h2&v[e][0] else 0
                elif (v[e][0]&h2) and (v[e2][0]&h): z=F
                else: z=closed(e,e2)
                if z: cc[ids[state(h2,e2,r)]]|=z
            self.R.append(list(rc.items())); self.C.append(list(cc.items()))
        state.cache_clear()
    def solve(self,good):
        allm=(1<<len(good))-1
        bs=[sum(1<<j for j,m in enumerate(good) if m>>i&1) for i in range(26)]
        @lru_cache(None)
        def val(z):
            if z&F: return allm
            ans=0
            for i in bits(z): ans|=bs[i]
            return ans
        C=[[(j,val(z)) for j,z in row if val(z)] for row in self.C]
        R=[[(j,val(z)) for j,z in row if val(z)] for row in self.R]
        w=[val(z) for z in self.cap]; hist=[w[self.start].bit_count()]
        while w[self.start]!=allm:
            rr=[]
            for row in R:
                bad=0
                for j,q in row: bad|=q & ~w[j]
                rr.append(allm^bad)
            u=w.copy()
            for i,row in enumerate(C):
                if w[i]!=allm:
                    for j,q in row: u[i]|=rr[j]&q
            if u==w: break
            hist.append((u[self.start]^w[self.start]).bit_count()); w=u
        return hist,[good[j] for j in bits(allm^w[self.start])]

def direct(g,m):
    r=g.idx[8,0,0]; N=g.adj(m); cl=[x|1<<i for i,x in enumerate(N)]
    for i in bits(g.fix[0]|1):
        s,a,b=g.v[i]
        if a>1 or b>1: continue
        rest=cl[r]&~cl[i]
        for j in bits(g.fix[1]|2):
            t,c,d=g.v[j]
            if c>max(1,a+1) or d>max(1,b+1): continue
            opts=g.fix[2]|4; need=rest&~cl[j]
            while opts and need:
                x=need&-need; need-=x; opts &= cl[x.bit_length()-1]
            if opts: return True
    return False

start=monotonic(); stages={}; ds={}; dcache={}; lefts=set()
for A,B in [(6,6)]+[p for p in combinations_with_replacement(range(1,7),2) if p!=(6,6)]:
    g=Grid(A,B); good=g.survivors()
    key=(min(A,3),min(B,3))
    if key not in stages: stages[key]=Stages(*key)
    hist,left=stages[key].solve(good)
    key=(min(A,5),min(B,5))
    if left and key not in ds: ds[key]=Grid(*key)
    deep=[]
    for m in left:
        k=key+(m,)
        if k not in dcache: dcache[k]=direct(ds[key],m)
        if not dcache[k]: deep.append(m)
    print((A,B),"masks",1<<g.active.bit_count(),"gamma4 & P6free",len(good),
          "restricted wins by turn",hist,"extra direct wins",len(left)-len(deep),
          "unresolved",len(deep),deep[:12],"sec",round(monotonic()-start,1),flush=True)
    lefts.update(deep)
print("Distinct unresolved active masks:",len(lefts),sorted(lefts)[:100],flush=True)
```
