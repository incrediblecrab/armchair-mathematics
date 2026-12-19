```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np
from pysat.solvers import Minisat22

# Reopen the pins that failed on SATB. For any core-valid map let X=0,Y=1,
# S,T in {2,3}. An ear on the A/B arc must avoid 0/1, respectively, in
# its pair of neighbor colors. An ear at S or T with pair {0,1} needs
# U or V in {2,3}; other hubs need no help beyond X,Y. With zero needy
# hubs use U,V=0,1; with one use a color in {2,3} different from S at
# the needy hub and 0 at the other. With two use U,V=2,3: each arc
# then contains a core neighbor of S colored 0 or 1. Thus X,Y pass too.
bit = [1 << i for i in range(4)]
cap = lambda m: 15 if m.bit_count() >= 3 else m
M = [m for m in range(1,16) if cap(m)==m]
Q = [(a,b,m,n) for a,b in product(range(4),repeat=2)
     for m in M if m&bit[b] for n in M if n&bit[a]]
I = {s:i for i,s in enumerate(Q)}
D = np.array([[a==c and b==d and (m&k)==k and (n&l)==l
               for c,d,k,l in Q] for a,b,m,n in Q])
def ok(t,d,m):
    if d>=3: return m==15
    return m.bit_count()==2 and not (m & {"S":0,"T":0,"A":1,"B":2}[t])
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
@lru_cache(None)
def unpack(k):
    return np.unpackbits(np.frombuffer(k.to_bytes(50,"little"),np.uint8),
                         bitorder="little").astype(bool)
@lru_cache(None)
def arcs(t,d):
    p=[(i,j,I[a,b,cap(m|bit[b]),cap(l|bit[a])])
       for i,(a,c,m,n) in enumerate(Q) for j,(cc,b,k,l) in enumerate(Q)
       if c==cc and ok(t,d,cap(n|k))]
    return np.array(p,dtype=np.intp).T
@lru_cache(None)
def join(i,j,t,d):
    u,v,z=arcs(t,d)
    active=np.zeros(400,bool)
    active[z[unpack(i)[u]&unpack(j)[v]]]=True
    return pack(D[active].any(axis=0))
@lru_cache(None)
def terminal(x,y,a,b):
    return pack(np.array([ok(x,a,m) and ok(y,b,n) for _,_,m,n in Q]))

# Actual labeled octets (or larger examples) are checked directly.
# tree "." = edge; "(LR)" = the two intervals joined by a triangle.
def disk(word,tree):
    k=len(word)
    C=[set() for _ in word]
    def edge(N,i,j): N[i].add(j); N[j].add(i)
    it=iter(tree)
    def interval(i):
        s=next(it)
        if s==".":
            edge(C,i,i+1)
            return i+1
        assert s=="("
        j=interval(interval(i))
        assert next(it)==")"
        edge(C,i,j)
        return j
    assert interval(0)==k-1 and next(it,None) is None
    N=[s.copy() for s in C]+[set() for _ in range(4)]
    X,U,Y,V=range(k,k+4)
    for a,b in ((X,U),(U,Y),(Y,V),(V,X)): edge(N,a,b)
    for i,t in enumerate(word):
        for j in {"A":[X],"B":[Y],"S":[X,Y,U],"T":[X,Y,V]}[t]:
            edge(N,i,j)
    return C,N
def retest(word,tree):
    C,N=disk(word,tree)
    x=lambda i,c: 1+4*i+c
    ns=len(word)
    def demands(adj):
        for s in adj:
            for forbidden in combinations(range(4),min(3,len(s))-1):
                yield [x(i,c) for i in s for c in range(4) if c not in forbidden]
    base=list(demands(N))
    for i in range(len(N)):
        base.append([x(i,c) for c in range(4)])
        base.extend([-x(i,a),-x(i,b)] for a,b in combinations(range(4),2))
    ans=[]
    for corevalid,pinUV in [(True,True),(True,False),(False,False)]:
        clauses=base+(list(demands(C)) if corevalid else [])
        pins=[x(ns,0),x(ns+2,1)]
        if pinUV: pins.extend([x(ns+1,0),x(ns+3,1)])
        with Minisat22(bootstrap_with=clauses) as sat:
            if not sat.solve(assumptions=pins):
                ans.append(None)
            else:
                model=set(sat.get_model())
                c=[next(j for j in range(4) if x(i,j) in model) for i in range(len(N))]
                for adj in [N]+([C] if corevalid else []):
                    assert all(len({c[i] for i in s})>=min(3,len(s)) for s in adj)
                ans.append("".join(map(str,c)))
    return ans
print("SATB, vertex order S A T B X U Y V; pinned/core-valid, free/core-valid, free/unrestricted:",
      retest("SATB","(.(..))"),flush=True)

B={}
for x,y in ["SA","ST","AA","AT","TB","BB"]:
    k=pack(np.array([(x not in "ST" or a>=2) and (y not in "ST" or b>=2)
                     and m==bit[b] and n==bit[a] for a,b,m,n in Q]))
    B[x,y,1,1]={k:(x+y,".")}
def insert(rows,k,data):
    if any((e&k)==e for e in rows): return
    for e in [e for e in rows if e&k==k]: del rows[e]
    rows[k]=data
for depth in range(25):
    old={g:set(rows) for g,rows in B.items()}
    snapshot=[(*g,k,w,s) for g,rows in B.items() for k,(w,s) in rows.items()]
    for x,t,a,c,i,w,s in snapshot:
        for tt,y,cc,b,j,ww,ss in snapshot:
            if t==tt:
                g=x,y,min(3,a+1),min(3,b+1)
                insert(B.setdefault(g,{}),join(i,j,t,min(3,c+cc)),(w+ww[1:],"("+s+ss+")"))
    fail=sorted({(w,s) for (x,y,a,b),rows in B.items()
                 if x=="S" and y in "TB" and min(a,b)>=2 for k,(w,s) in rows.items()
                 if not k&terminal(x,y,a,b)},key=lambda z:(len(z[0]),z))
    print("depth",depth+1,"profile minima",sum(map(len,B.values())),
          "distinct joins",join.cache_info().misses,"failures",len(fail),flush=True)
    if fail:
        for w,s in fail[:5]: print("exact disk retest",w,s,retest(w,s),flush=True)
        break
    if old=={g:set(rows) for g,rows in B.items()}:
        print("all marked polygon sizes closed: exact joint core/disk validity")
        break
    if sum(map(len,B.values()))>900:
        print("finite-depth size guard")
        break
```
