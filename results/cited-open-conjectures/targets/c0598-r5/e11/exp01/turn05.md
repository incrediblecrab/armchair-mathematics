```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# A stronger rooted seed. Keep s=4 and i=0 fixed; the robber stays in a
# component K outside N[s,i]. Some leaf j nonadjacent to i contacts K:
# otherwise the at most one other leaf dominates all of K. Walk cop 3 to j.
# For a winning robber y outside N[j], its component L in K-N[j] has a
# boundary vertex x in K adjacent to j. Every such x is complete to L:
# a change along an edge of L would induce i,s,j,x,l,l'. Switch
# (s,i,j)->(j,s,x). A winning reply u must see i: otherwise u is still
# in L and sees x. Thus s,j,x,y,u,i is an induced C6, and the states
# ((s,i,j),y) and ((s,j,x),u) must BOTH survive in the very same graph.
E=tuple(combinations(range(4),2))
def bits(x):
    while x:
        z=x&-x
        yield z.bit_length()-1
        x-=z
def rel(b,p):
    return sum(((b>>E.index(tuple(sorted((p[i],p[j])))))&1)<<t for t,(i,j) in enumerate(E))
def graph(n,edges):
    A=[0]*n
    for u,v in edges:
        A[u]|=1<<v
        A[v]|=1<<u
    return tuple(A)
def add(A,m):
    return tuple(x|(((m>>i)&1)<<len(A)) for i,x in enumerate(A))+(m,)
def p6(A):
    def go(v,t,l):
        if l==1:return bool(A[v]&t)
        z=t&~(A[v]|(1<<v))
        return any(go(w,z,l-1) for w in bits(t&A[v]))
    return any(go(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))
def private(m):
    q=m&31
    return q if q in (1,2,4,8) else 0
def private_ok(A):
    return all(not (private(A[i]) and private(A[j]) and private(A[i])!=private(A[j])
                        and A[i]>>j&1) for i,j in combinations(range(5,len(A)),2))
def cats(q):
    d={}
    for p in permutations(range(6)):
        if q==4 and abs(p[4]-p[5])!=1:continue
        k=sum(1<<t for t,(i,j) in enumerate(combinations(range(q),2)) if abs(p[i]-p[j])==1)
        v=tuple(sum(1<<i for i in range(q) if abs(p[i]-p[j])==1) for j in range(q,6))
        d.setdefault(k,set()).add(v)
    return d
cat={q:cats(q) for q in (4,5)}
@lru_cache(None)
def subsets(n,q):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),q)]
def patterns(A,q):
    for I,es in subsets(len(A),q):
        k=sum(((A[i]>>j)&1)<<t for t,(i,j) in enumerate(es))
        if k in cat[q]: yield I,cat[q][k]
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(maxsize=40000)
def cube(n,I,m):
    a=(1<<(1<<n))-1
    for t,i in enumerate(I):
        a &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return a
Q=tuple(range(5))
def extensions(A):
    n=len(A)
    ok=((1<<(1<<n))-1)&~cube(n,Q,0)
    for I,B in patterns(A,5):
        for m, in B:ok &= ~cube(n,I,m)
    for i in range(5,n):
        if (p:=private(A[i])):
            for q in (1,2,4,8):
                if q!=p: ok &= ~(coord(n,i)&cube(n,Q,q))
    return ok

class Model:
    def __init__(self,A):
        self.A=A
        self.n=n=len(A)
        self.ok=ok=extensions(A)
        xs=list(bits(ok))
        typ={m:ok for m in xs}
        for I,B in patterns(A,4):
            groups={}
            for x,y in B:
                groups.setdefault(x,0)
                groups[x]|=cube(n,I,y)
            for x,bad in groups.items():
                if bad&ok:
                    for m in bits(cube(n,I,x)&ok):typ[m]&=~bad
        for p in (1,2,4,8):
            bad=0
            for q in (1,2,4,8):
                if p!=q:bad|=cube(n,Q,q)
            for m in bits(cube(n,Q,p)&ok):typ[m]&=~bad
        self.nb={i:a|(1<<i)|((ok&coord(n,i))<<n) for i,a in enumerate(A)}
        self.nb.update({n+m:m|((t|(1<<m))<<n) for m,t in typ.items()})
        self.cs=cs=list(combinations_with_replacement(range(n),3))
        self.ix=ix={c:k for k,c in enumerate(cs)}
        moves=[list(bits(a|(1<<i))) for i,a in enumerate(A)]
        self.mv=[tuple({ix[tuple(sorted(t))] for t in product(*(moves[i] for i in c))}) for c in cs]
        full=((1<<n)-1)|(ok<<n)
        self.T=[full&~(self.nb[i]|self.nb[j]|self.nb[k]) for i,j,k in cs]
    def solve(self,req):
        T=self.T
        req=[(self.ix[c],r) for c,r in req]
        h=0
        while True:
            if 0 in T:return False,T,("opening",h)
            if any(not T[k]>>r&1 for k,r in req):return False,T,("required",h)
            cache={}
            for s in set(T):
                z=0
                for i in bits(s):z|=self.nb[i]
                cache[s]=z
            reach=[cache[s] for s in T]
            U=[]
            for s,mv in zip(T,self.mv):
                for k in mv:
                    s&=reach[k]
                    if not s:break
                U.append(s)
            if U==T:return True,T,("live",h)
            T=U;h+=1
    def branch(self,T,req):
        n=self.n;named=(1<<n)-1
        opts=[]
        def offer(kind,c,S):
            opts.append((S.bit_count(),kind,c,S))
        for p in (1,2,4,8):
            if all(private(a)!=p for a in self.A[5:]):
                offer("private",(p,), (self.ok&cube(n,Q,p))<<n)
        for c,r in req:
            for d in self.mv[self.ix[c]]:
                s=self.nb[r]&T[d]
                if not s&named: offer("reply",self.cs[d],s)
        for c,s in zip(self.cs,T):
            if not s&named:offer("opening",c,s)
        if not opts:return None
        _,kind,c,S=min(opts)
        return kind,c,[v-n for v in bits(S)]

def cycle_cases(b):
    aut=[p for p in permutations(range(4)) if p[0]==0 and rel(b,p)==b]
    seen=set()
    for j in (1,2,3):
        if not (b>>(j-1)&1):continue
        for a,y,u in product(range(1,16),repeat=3):
            if a&1 or not a>>j&1 or y&((1<<j)|1) or not u&1 or u>>j&1:continue
            key=(j,a,y,u)
            if key in seen:continue
            for p in aut:
                def tr(m):return sum(((m>>p[k])&1)<<k for k in range(4))
                seen.add((p.index(j),tr(a),tr(y),tr(u)))
            es=[e for t,e in enumerate(E) if not b>>t&1]+[(i,4) for i in range(4)]
            es += [(5,6),(6,7)]+[(k,v) for v,m in enumerate((a,y,u),5) for k in bits(m)]
            yield key,graph(8,es),[(tuple(sorted((0,4,j))),6),(tuple(sorted((4,j,5))),7)]

beg=time.monotonic()
live=[]
for b in (7,15,30,31,63):
    cnt=Counter()
    for key,A,req in cycle_cases(b):
        cnt["orbits"]+=1
        if p6(A) or not private_ok(A):continue
        cnt["compatible"]+=1
        M=Model(A)
        ok,T,w=M.solve(req)
        if not ok:cnt[w]+=1;continue
        br=M.branch(T,req)
        if br is not None and not br[2]:cnt["missing private"]+=1;continue
        live.append((b,key,A,req,br))
        cnt["survive"]+=1
    print("b",b,"rooted switch C6:",dict(cnt),flush=True)
print("branch counts (obligation, alternatives):",dict(Counter((br[0],len(br[2])) if br else None for *_,br in live)),flush=True)
# Fully close small search trees first, retaining all required states.
stats=Counter();examples={};closed=Counter()
def dfs(A,req,br,depth):
    if br is None:return "no forced new vertex"
    if not br[2]:return "closed"
    if depth==0 or len(br[2])>12 or time.monotonic()-beg>240:return "cutoff"
    kind,c,ms=br
    unknown=False
    for m in ms:
        B=add(A,m);assert private_ok(B) and not p6(B)
        R=req+([(c,len(A))] if kind!="private" else [])
        N=Model(B);ok,T,w=N.solve(R)
        stats[(len(B),w[0])]+=1
        if ok:
            result=dfs(B,R,N.branch(T,R),depth-1)
            if result!="closed":return result
    return "closed"
for b,key,A,R,br in sorted(live,key=lambda t:len(t[-1][2]) if t[-1] else 999):
    if time.monotonic()-beg>247:break
    z=dfs(A,R,br,4)
    closed[b,z]+=1
    if (b,z) not in examples:examples[b,z]=(key,br)
print("refinements",dict(stats),"root outcomes",dict(closed))
print("first example per outcome",examples)
```
