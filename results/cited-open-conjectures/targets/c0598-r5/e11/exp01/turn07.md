```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Feed the full surviving (i,j,x-mask,y-mask,u-mask) relation into the
# named game, not just its projection into the game on Q. A winning y at
# (s,i,j) constrains EVERY neighbor x missing s,i and seeing j, whether
# x is ever a winning robber position or not.
E=tuple(combinations(range(4),2)); Q=tuple(range(5))
previous={
  7:{(1,6,12,13),(1,14,12,13)},
 63:{(1,2,12,1),(1,2,12,13),(1,6,8,5),(1,6,12,5),
      (1,14,4,13),(1,14,12,13)}}
def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x-=z
def base(b):
    A=[16]*4+[15]
    for k,(i,j) in enumerate(E):
        if not b>>k&1:A[i]|=1<<j;A[j]|=1<<i
    return tuple(A)
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
def priv(m):
    q=m&31
    return q if q in (1,2,4,8) else 0
def catalog(q):
    B={}
    for p in permutations(range(6)):
        if q==4 and abs(p[4]-p[5])!=1:continue
        k=sum(1<<t for t,(i,j) in enumerate(combinations(range(q),2)) if abs(p[i]-p[j])==1)
        v=tuple(sum(1<<i for i in range(q) if abs(p[i]-p[j])==1) for j in range(q,6))
        B.setdefault(k,set()).add(v)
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
@lru_cache(maxsize=24000)
def cube(n,I,m):
    a=(1<<(1<<n))-1
    for t,i in enumerate(I):a &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return a
def exts(A):
    n=len(A);ok=((1<<(1<<n))-1)&~cube(n,Q,0)
    for I,B in patterns(A,5):
        for m, in B:ok &= ~cube(n,I,m)
    for i in range(5,n):
        if (p:=priv(A[i])):
            for q in (1,2,4,8):
                if q!=p:ok &= ~(coord(n,i)&cube(n,Q,q))
    return ok
def tr(m,p):
    return sum(((m>>p[k])&1)<<k for k in range(4))
def relation(b,keys):
    A=base(b);perm=[p for p in permutations(range(4))
        if all(bool(A[i]>>j&1)==bool(A[p[i]]>>p[j]&1) for i,j in E)]
    R={}
    for j,x,y,u in keys:
        for p in perm:
            k=(p.index(0),p.index(j),tr(x,p),tr(y,p))
            R.setdefault(k,set()).add(tr(u,p))
    return R,{p.index(0) for p in perm}

def seed(b,key):
    j,x,y,u=key
    return add(add(add(base(b),x),32|y),64|u),(((0,j,4),6),((j,4,5),7))

class Refine:
    def __init__(self,b,keys):
        self.b=b;self.R,self.roots=relation(b,keys)
        self.nodes=Counter();self.leaves=Counter()
    def model(self,A,req):
        n=len(A); named=(1<<n)-1; R=self.R
        def roles(c):
            if len(set(c))!=3 or 4 not in c or max(c)>4:return ()
            return [(i,j) for i,j in permutations((c[0],c[1]))
                    if i in self.roots and not A[i]>>j&1]
        def relevant(i,j,m):
            return 0<m<16 and not m>>i&1 and m>>j&1
        ok=exts(A)
        # Existence of a required winner also constrains which new vertices
        # can exist anywhere in the graph, independently of the robber play.
        for c,r in req:
            for i,j in roles(c):
                y=A[r]&31
                for m in range(1,16):
                    if relevant(i,j,m) and not R.get((i,j,m,y)):
                        if any(A[r]>>v&1 and A[v]&31==m for v in range(5,n)):
                            return False,"named contact"
                        ok &= ~(coord(n,r)&cube(n,Q,m))
        xs=list(bits(ok))
        pvt={p for p in (1,2,4,8) if not any(priv(v)==p for v in A[5:])}
        if any(not ok&cube(n,Q,p) for p in pvt):return False,"private"
        typ={m:ok for m in xs}
        for I,B in patterns(A,4):
            groups={}
            for x,y in B:groups[x]=groups.get(x,0)|cube(n,I,y)
            for x,bad in groups.items():
                if bad&ok:
                    for m in bits(cube(n,I,x)&ok):typ[m]&=~bad
        for p in (1,2,4,8):
            bad=sum(cube(n,Q,q) for q in (1,2,4,8) if q!=p)
            for m in bits(cube(n,Q,p)&ok):typ[m]&=~bad
        nb={i:a|(1<<i)|((ok&coord(n,i))<<n) for i,a in enumerate(A)}
        nb.update({n+m:m|((t|(1<<m))<<n) for m,t in typ.items()})
        full=named|(ok<<n)
        # group 0 means 'not an exterior vertex missing s'. In particular
        # no Q vertex can inadvertently be used as x, y, or u.
        group={m:((cube(n,Q,m)&ok)<<n)|sum(1<<i for i in range(5,n) if A[i]&31==m)
               for m in range(1,16)}
        group[0]=full^sum(group.values())
        cs=list(combinations_with_replacement(range(n),3));ix={c:k for k,c in enumerate(cs)}
        moves=[list(bits(a|(1<<i))) for i,a in enumerate(A)]
        mv=[tuple({ix[tuple(sorted(t))] for t in product(*(moves[i] for i in c))}) for c in cs]
        T=[full&~(nb[i]|nb[j]|nb[k]) for i,j,k in cs]
        # permit[c][y] contains potential neighbors of winning y. The
        # switch list handles each actual named x using the full u mask.
        permit={};switch={}
        for d,c in enumerate(cs):
            rs=roles(c)
            if not rs:continue
            pp={};ss=[]
            for y in range(1,16):
                if not group[y]&T[d]:continue
                bad=0
                for i,j in rs:
                    for x in range(1,16):
                        if relevant(i,j,x) and not R.get((i,j,x,y)):bad|=group[x]
                    for v in range(5,n):
                        x=A[v]&31
                        if not relevant(i,j,x):continue
                        us=R.get((i,j,x,y),())
                        target=sum(group[u] for u in us)
                        D=ix[tuple(sorted((4,j,v)))]
                        assert D in mv[d]
                        ss.append((group[y]&nb[v],D,target))
                pp[y]=full&~bad
                for v in bits(bad&named):
                    T[d]&=~(group[y]&nb[v])
            permit[d]=pp;switch[d]=ss
        def reach(S,cache):
            if S not in cache:
                t=0
                for i in bits(S):t|=nb[i]
                cache[S]=t
            return cache[S]
        rnd=0
        while True:
            if 0 in T:return False,("opening",rnd)
            if any(not T[ix[c]]>>r&1 for c,r in req):return False,("state",rnd)
            cache={0:0};rc={}
            def back(d,S):
                if d not in permit:return reach(S,cache)
                k=d,S
                if k not in rc:
                    a=0
                    for y,P in permit[d].items():a|=P&reach(S&group[y],cache)
                    rc[k]=a
                return rc[k]
            U=[];reachall=[back(d,t) for d,t in enumerate(T)]
            for k,(s,ds) in enumerate(zip(T,mv)):
                for d in ds:
                    s&=reachall[d]
                    if not s:break
                if s and k in permit:
                    for y,P in permit[k].items():
                        z=s&group[y]
                        if not z:continue
                        for d in ds:
                            if T[d]&~P:z&=back(d,T[d]&P)
                            if not z:break
                        s=(s&~group[y])|z
                    for affected,d,us in switch[k]:
                        if s&affected:s&=~affected|back(d,T[d]&us)
                U.append(s)
            if U==T:break
            rnd+=1;T=U
        opts=[]
        def offer(kind,c,S):
            opts.append((S.bit_count(),kind,c,S))
        for p in pvt:offer("private",(p,),(ok&cube(n,Q,p))<<n)
        for c,r in req:
            k=ix[c];y=A[r]&31
            for d in mv[k]:
                s=nb[r]&T[d]
                if k in permit:s&=permit[k][y]
                if d in permit:
                    s &= sum(group[t] for t,P in permit[d].items() if P>>r&1)
                for affected,j,us in switch.get(k,()):
                    if d==j and affected>>r&1:s&=us
                if not s&named:offer("reply",cs[d],s)
        for c,s in zip(cs,T):
            if not s&named:offer("opening",c,s)
        if not opts:return None,"named options"
        _,kind,c,S=min(opts)
        if not S:return False,"no reply"
        return (kind,c,list(bits(S>>n))),"split"
    def dfs(self,A,req,depth,end):
        if time.monotonic()>end:return True,"time"
        self.nodes[len(A)]+=1
        br,why=self.model(A,req)
        if br is False:
            self.leaves[why]+=1
            return False,None
        if not br:return True,why
        kind,c,ms=br
        if not depth or len(ms)>20 or len(A)>=14:return True,(kind,c,len(ms),len(A))
        for m in ms:
            live,trace=self.dfs(add(A,m),req+(((c,len(A)),) if kind!="private" else ()),depth-1,end)
            if live:return True,(m,trace)
        return False,None

start=time.monotonic()
for b in (7,63):
    pool=previous[b]
    while pool:
        F=Refine(b,pool)
        keep=set()
        for key in sorted(pool):
            A,req=seed(b,key)
            live,trace=F.dfs(A,req,7,min(start+248,time.monotonic()+22))
            if live:keep.add(key)
            print("b,key",b,key,"unclosed" if live else "closed",trace,flush=True)
        print("pass",b,"keys",len(pool),"->",len(keep),"nodes",dict(F.nodes),"closures",dict(F.leaves),flush=True)
        if keep==pool:break
        pool=keep
    print("remaining",b,sorted(pool),flush=True)
```
