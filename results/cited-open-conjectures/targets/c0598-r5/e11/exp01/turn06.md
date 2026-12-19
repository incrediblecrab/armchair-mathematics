```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Repeat the rooted refinement, then feed surviving switches back into the
# game. If y wins at (s,i,j), EVERY neighbor x seeing j but missing s,i
# requires a compatible switch (i,j,x,y,u). This applies also when x was
# the robber's PREVIOUS vertex. Test this in both directions of each reply.
E=tuple(combinations(range(4),2)); Q=tuple(range(5))
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x-=a
def graph(n,edges):
    A=[0]*n
    for i,j in edges:A[i]|=1<<j;A[j]|=1<<i
    return tuple(A)
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
def p6(A):
    def go(v,z,k):
        if k==1:return bool(A[v]&z)
        t=z&~(A[v]|(1<<v))
        return any(go(w,t,k-1) for w in bits(A[v]&z))
    return any(go(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))
def rel(m,p):
    return sum(((m>>E.index(tuple(sorted((p[i],p[j])))))&1)<<t for t,(i,j) in enumerate(E))
def tr(m,p):
    return sum(((m>>p[k])&1)<<k for k in range(4))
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
@lru_cache(maxsize=40000)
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
def moves(A):
    cs=list(combinations_with_replacement(range(len(A)),3));ix={c:t for t,c in enumerate(cs)}
    lists=[tuple(bits(a|(1<<i))) for i,a in enumerate(A)]
    return cs,ix,[tuple({ix[tuple(sorted(t))] for t in product(*(lists[i] for i in c))}) for c in cs]

class Model:
    def __init__(self,A):
        self.A=A;self.n=n=len(A);self.ok=ok=exts(A)
        xs=list(bits(ok))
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
        self.nb={i:a|(1<<i)|((ok&coord(n,i))<<n) for i,a in enumerate(A)}
        self.nb.update({n+m:m|((t|(1<<m))<<n) for m,t in typ.items()})
        self.cs,self.ix,self.mv=moves(A)
        full=((1<<n)-1)|(ok<<n)
        self.T=[full&~(self.nb[i]|self.nb[j]|self.nb[k]) for i,j,k in self.cs]
    def branch(self,req):
        n=self.n;named=(1<<n)-1
        T=self.T
        while True:
            if 0 in T or any(not T[self.ix[c]]>>r&1 for c,r in req):return False
            cache={}
            for s in set(T):
                z=0
                for i in bits(s):z|=self.nb[i]
                cache[s]=z
            reach=[cache[s] for s in T];U=[]
            for s,mv in zip(T,self.mv):
                for k in mv:
                    s&=reach[k]
                    if not s:break
                U.append(s)
            if U==T:break
            T=U
        opts=[]
        def offer(kind,c,S):opts.append((S.bit_count(),kind,c,S))
        for p in (1,2,4,8):
            if all(priv(a)!=p for a in self.A[5:]):offer("private",(p,),(self.ok&cube(n,Q,p))<<n)
        for c,r in req:
            for d in self.mv[self.ix[c]]:
                s=self.nb[r]&T[d]
                if not s&named:offer("reply",self.cs[d],s)
        for c,s in zip(self.cs,T):
            if not s&named:offer("opening",c,s)
        if not opts:return None
        _,kind,c,S=min(opts)
        return (kind,c,list(bits(S>>n))) if S else False

def base(b):
    return graph(5,[e for j,e in enumerate(E) if not b>>j&1]+[(i,4) for i in range(4)])
def seeds(b):
    A=base(b)
    aut=[p for p in permutations(range(4)) if p[0]==0 and rel(b,p)==b]
    seen=set()
    for j in (1,2,3):
        if A[0]>>j&1:continue
        for x,y,u in product(range(1,16),repeat=3):
            if x&1 or not x>>j&1 or y&((1<<j)|1) or not u&1 or u>>j&1:continue
            key=(j,x,y,u)
            if key in seen:continue
            for p in aut:seen.add((p.index(j),tr(x,p),tr(y,p),tr(u,p)))
            B=add(add(add(A,x),y|32),u|64)
            if p6(B) or any(priv(B[i]) and priv(B[k]) and priv(B[i])!=priv(B[k])
                     and B[i]>>k&1 for i,k in combinations((5,6,7),2)):continue
            yield key,B,[((0,j,4),6),((j,4,5),7)]

# Abstract game restricted to cops on Q with s always occupied. A vertex
# type is its nonempty mask on the four leaves (no contact with s).
def feedback(b,keys):
    A=base(b);aut=[p for p in permutations(range(4)) if rel(b,p)==b]
    roots={p.index(0) for p in aut}
    cs,ix,mv=moves(A)
    states={(c,m) for c in cs if 4 in c for m in range(1,16) if all(not m>>i&1 for i in c)}
    dest={c:[cs[d] for d in mv[ix[c]] if 4 in cs[d]] for c,m in states}
    edge={(m,t) for m,t in product(range(1,16),repeat=2)
          if (m==t or not(priv(m) and priv(t))) and not p6(add(add(A,m),t|32))}
    old=set(keys);hist=[]
    while True:
        allowed={(p.index(0),p.index(j),tr(x,p),tr(y,p))
                 for j,x,y,u in old for p in aut}
        def permits(c,m,t):
            for i,j in permutations([z for z in c if z!=4],2):
                if i==j or i not in roots or A[i]>>j&1:continue
                if not t>>i&1 and t>>j&1 and (i,j,t,m) not in allowed:return False
            return True
        T=set(states)
        while True:
            U={(c,m) for c,m in T if all(any((d,t) in T and (m==t or
                ((m,t) in edge and permits(c,m,t) and permits(d,t,m))) for t in range(1,16)) for d in dest[c])}
            if U==T:break
            T=U
        new={key for key in old if ((0,key[0],4),key[2]) in T}
        hist.append((len(old),len(T),len(new)))
        if not new or new==old:return new,hist
        old=new

start=time.monotonic()
for b in (30,7,15,31,63):
    # Bound CPU, not the hypothetical graph order. An unprocessed branch
    # always counts as LIVE. First exploit feedback before deep refinements.
    cases={key:(B,req) for key,B,req in seeds(b)}
    pool,h=feedback(b,cases)
    cache={};nodes=Counter()
    def refine(B,R,depth,deadline):
        k=(B,tuple(R))
        if k not in cache:
            cache[k]=Model(B).branch(R);nodes[len(B)]+=1
        br=cache[k]
        if br is False:return False
        if br is None or depth==0 or len(br[2])>12 or time.monotonic()>deadline:return True
        kind,c,ms=br
        return any(refine(add(B,m),R+([(c,len(B))] if kind!="private" else []),depth-1,deadline) for m in ms)
    print("b",b,"compatible",len(cases),"initial feedback",h,flush=True)
    for depth in (0,1,2,3,4,5):
        if not pool:break
        deadline=min(start+245,time.monotonic()+12)
        tested=0;bad=set()
        for key in sorted(pool):
            if time.monotonic()>deadline:break
            B,R=cases[key];tested+=1
            if not refine(B,R,depth,deadline):bad.add(key)
        pool,h=feedback(b,pool-bad)
        print(" depth",depth,"tested",tested,"direct deletions",len(bad),"feedback",h,flush=True)
        if time.monotonic()>start+245:break
    print(" remaining keys",sorted(pool),"refinement nodes",dict(nodes),flush=True)
    if time.monotonic()>start+245:break
```
