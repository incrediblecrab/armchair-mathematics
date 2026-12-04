```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Missing-private audit: if deleting a leaf leaves a dominating four-star,
# choose its center s=4 and a WINNING private robber i=0 against (1,2,3).
# Now Q4={1,2,3,4} dominates, and i misses 1,2,3. With guards s,i the
# robber's component must contact at least TWO of leaves 1,2,3; otherwise
# a third cop walks to its sole contact and catches. Each contacting j
# yields a switch C6 as in turn 5. Thus at least two different j must
# have a realizable switch for this very same i, which must itself win
# at (1,2,3). No earlier four-vertex prerequisite is assumed here.
E=tuple(combinations(range(4),2)); Q=(0,1,2,3,4); oldQ=(1,2,3,4)
def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x-=z
def add(A,m):
    return tuple(x|(((m>>i)&1)<<len(A)) for i,x in enumerate(A))+(m,)
def path6(A):
    def go(v,m,d):
        if d==1:return bool(A[v]&m)
        rest=m&~(A[v]|(1<<v))
        return any(go(w,rest,d-1) for w in bits(A[v]&m))
    return any(go(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))
def rel(m,p):
    return sum(((m>>E.index(tuple(sorted((p[i],p[j])))))&1)<<t for t,(i,j) in enumerate(E))
def tr(m,p):
    return sum(((m>>p[k])&1)<<k for k in range(4))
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
@lru_cache(maxsize=13000)
def cube(n,I,m):
    a=(1<<(1<<n))-1
    for t,i in enumerate(I):a &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return a
def base(b):
    # b uses original order (center,1,2,3). New vertex 0 is its private.
    A=[16]*4+[15]
    for k,(i,j) in enumerate(E):
        if i and b>>k&1:A[i]|=1<<j;A[j]|=1<<i
    return tuple(A)
def seeds(b):
    aut=[p for p in permutations(range(4)) if p[0]==0 and rel(b,p)==b]
    seen=set();cases={}
    for j in (1,2,3):
        for x,y,u in product(range(2,16),repeat=3):
            if x&1 or not x>>j&1 or y&((1<<j)|1) or not u&1 or u>>j&1:continue
            key=(j,x,y,u)
            if key in seen:continue
            for p in aut:seen.add((p.index(j),tr(x,p),tr(y,p),tr(u,p)))
            A=add(add(add(base(b),x),32|y),64|u)
            if not path6(A):
                cases[key]=(A,(((1,2,3),0),((0,j,4),6),((j,4,5),7)))
    return aut,cases

class Run:
    def __init__(self,b,aut,keys):
        self.b=b;self.nodes=Counter();self.leaves=Counter()
        self.rel={}
        for j,x,y,u in keys:
            for p in aut:self.rel.setdefault((p.index(j),tr(x,p),tr(y,p)),set()).add(tr(u,p))
    def model(self,A,R):
        n=len(A);named=(1<<n)-1
        ok=((1<<(1<<n))-1)&~cube(n,oldQ,0)
        for I,B in patterns(A,5):
            for m, in B:ok&=~cube(n,I,m)
        def role(c):
            return c[1] if c[0]==0 and c[2]==4 and 0<c[1]<4 else 0
        for c,r in R:
            if not (j:=role(c)):continue
            for x in (2,4,6,8,10,12,14):
                if not x>>j&1 or (j,x,A[r]&31) in self.rel:continue
                if any(A[r]>>v&1 and A[v]&31==x for v in range(5,n)):return False,"forbidden neighbor"
                ok&=~(cube(n,Q,x)&coord(n,r))
        xs=list(bits(ok))
        typ={m:ok for m in xs}
        for I,B in patterns(A,4):
            groups={}
            for x,y in B:groups[x]=groups.get(x,0)|cube(n,I,y)
            for x,bad in groups.items():
                if bad&ok:
                    for m in bits(cube(n,I,x)&ok):typ[m]&=~bad
        nb={i:a|(1<<i)|((ok&coord(n,i))<<n) for i,a in enumerate(A)}
        nb.update({n+m:m|((t|(1<<m))<<n) for m,t in typ.items()})
        full=named|(ok<<n)
        cs=list(combinations_with_replacement(range(n),3));ix={c:k for k,c in enumerate(cs)}
        moves=[list(bits(a|(1<<i))) for i,a in enumerate(A)]
        mv=[tuple({ix[tuple(sorted(t))] for t in product(*(moves[i] for i in c))}) for c in cs]
        T=[full&~(nb[i]|nb[j]|nb[k]) for i,j,k in cs]
        group={m:((cube(n,Q,m)&ok)<<n)|sum(1<<r for r in range(5,n) if A[r]&31==m) for m in range(2,16)}
        sw={};per={}
        for k,c in enumerate(cs):
            if not (j:=role(c)):continue
            sw[k]=[];per[k]={}
            for y in (2,4,6,8,10,12,14):
                if y>>j&1:continue
                bad=0
                for x in (2,4,6,8,10,12,14):
                    if not x>>j&1:continue
                    us=self.rel.get((j,x,y),())
                    if not us:bad|=group[x]
                    target=sum(group[u] for u in us)
                    for h in bits(group[x]&named):
                        d=ix[tuple(sorted((4,j,h)))]
                        assert d in mv[k]
                        sw[k].append((group[y]&nb[h],d,target))
                per[k][y]=full&~bad
                for h in bits(bad&named):T[k]&=~(nb[h]&group[y])
        fixed={}
        for c,r in R:fixed[ix[c]]=fixed.get(ix[c],0)|(1<<r)
        while True:
            if 0 in T or any(w&~T[d] for d,w in fixed.items()):return False,"opening/required"
            cache={0:0};rc={}
            def reach(s):
                if s not in cache:
                    z=0
                    for v in bits(s):z|=nb[v]
                    cache[s]=z
                return cache[s]
            def back(d,s):
                if d not in per:return reach(s)
                if (d,s) not in rc:
                    z=0
                    for y,P in per[d].items():z|=P&reach(s&group[y])
                    rc[d,s]=z
                return rc[d,s]
            reachall=[back(d,s) for d,s in enumerate(T)]
            U=[]
            for k,(s,ds) in enumerate(zip(T,mv)):
                for d in ds:
                    s&=reachall[d]
                    if not s:break
                if s and k in per:
                    for y,P in per[k].items():
                        z=s&group[y]
                        for d in ds:
                            if not z:break
                            if T[d]&~P:z&=back(d,T[d]&P)
                        s=(s&~group[y])|z
                    for aff,d,us in sw[k]:
                        if s&aff:s&=~aff|back(d,T[d]&us)
                U.append(s)
            if U==T:break
            T=U
        opts=[]
        for k,rs in fixed.items():
            for r in bits(rs):
                for d in mv[k]:
                    s=nb[r]&T[d]
                    if k in per:s&=per[k][A[r]&31]
                    if d in per:s&=sum(group[y] for y,P in per[d].items() if P>>r&1)
                    for aff,h,us in sw.get(k,()):
                        if d==h and aff>>r&1:s&=us
                    if not s&named:opts.append((s.bit_count(),cs[d],s))
        for c,s in zip(cs,T):
            if not s&named:opts.append((s.bit_count(),c,s))
        if not opts:return None,"named alternatives"
        _,c,s=min(opts)
        return (c,list(bits(s>>n))),"split"
    def dfs(self,A,R,depth,end):
        if time.monotonic()>end:return True
        self.nodes[len(A)]+=1
        br,why=self.model(A,R)
        if br is False:
            self.leaves[why]+=1;return False
        if not br or depth==0 or len(br[1])>14:return True
        c,ms=br
        return any(self.dfs(add(A,m),R+((c,len(A)),),depth-1,end) for m in ms)

beg=time.monotonic()
for b in (7,31,63):
    aut,cases=seeds(b);pool=set(cases)
    end=min(beg+250,time.monotonic()+80)
    print("four-star",b,"P6-free switch representatives",len(pool),flush=True)
    for depth in (0,1,2,3,4,5):
        F=Run(b,aut,pool)
        left=set();tested=0
        for key in sorted(pool):
            if time.monotonic()>end:left.add(key);continue
            tested+=1
            if F.dfs(*cases[key],depth,end):left.add(key)
        labels={p.index(j) for j,x,y,u in left for p in aut}
        print(" depth",depth,"tested",tested,"survive",len(left),"contact labels",sorted(labels),
              "nodes",dict(F.nodes),"closures",dict(F.leaves),flush=True)
        pool=left
        if len(labels)<2 or time.monotonic()>end:break
    print("remaining exact switch keys",b,sorted(pool),flush=True)
```
