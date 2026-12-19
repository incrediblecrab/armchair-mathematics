```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from collections import Counter
from functools import lru_cache
import time

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

def tab(k):
    out={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def e(i,j): return int(abs(p.index(i)-p.index(j))==1)
        key=sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x=sum(e(i,k)<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        elif e(4,5): out.setdefault(key,{}).setdefault(x,set()).add(sum(e(i,5)<<i for i in range(k)))
    return out
P,Q=tab(5),tab(4)

def blocks(g,k,T,I,U):
    for sub in cb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(sub,2)))
        if key in T:
            b=[U]
            for v in sub: b=[x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,T[key]

def arena(g):
    n=len(g)
    U=(1<<(1<<n))-1
    I=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    V=I[0]|I[1]|I[2]|I[3]
    for b,f in blocks(g,5,P,I,U):
        for x in f: V&=~b[x]
    T=list(bits(V))
    U=(1<<len(T))-1
    I=[sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E=[U]*len(T)
    for b,f in blocks(g,4,Q,I,U):
        for x,Y in f.items():
            bad=0
            for y in Y: bad|=b[y]
            if bad:
                ok=~bad
                for j in bits(b[x]): E[j]&=ok
    N=[(g[v]|(1<<v))|(I[v]<<n) for v in range(n)]
    N += [t|((e|(1<<j))<<n) for j,(t,e) in enumerate(zip(T,E))]
    return T,N

def p6(g):
    def dfs(v,avail,k):
        opt=g[v]&avail
        if k==5: return bool(opt)
        return any(dfs(i,avail&~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))

def moves(g):
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(len(g)),3))
    J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return C,J,M

def solve(g,N,C,J,M,marks):
    req=[(J[c],1<<r) for c,r in marks]
    U=(1<<len(N))-1
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    rnd=0
    while all(S) and all(S[j]&r for j,r in req):
        cache={}
        for s in set(S):
            d=0
            for j in bits(s):
                d|=N[j]
                if d==U: break
            cache[s]=d
        dil=[cache[s] for s in S]
        new=[]
        for mv,s in zip(M,S):
            for j in mv:
                s&=dil[j]
                if not s: break
            new.append(s)
        if new==S: return S,rnd
        S=new
        rnd+=1
    return None,rnd

# Even a non-singleton reply set consisting mostly of seed vertices is
# useful: branch on which state is winning, not just on a new vertex.
# A known winning reply fulfills the clause without any branch.
def obligation(g,T,N,C,J,M,S,marks):
    n=len(g)
    known=[0]*len(C)
    queue=[]
    for c,r in marks:
        j=J[c]
        known[j]|=1<<r
        queue.append((j,r))
    clauses=[(j,s) for j,s in enumerate(S)]  # initial choice for each placement
    pos=0
    while True:
        while pos<len(queue):
            i,r=queue[pos]
            pos+=1
            clauses.extend((j,N[r]&S[j]) for j in M[i])
        changed=False
        for j,s in clauses:
            if known[j]&s: continue
            assert s
            if s&(s-1)==0 and s.bit_length()<=n:
                r=s.bit_length()-1
                known[j]|=s
                queue.append((j,r))
                changed=True
        if not changed: break
    seed=(1<<n)-1
    best=None
    for j,s in clauses:
        if s&known[j]: continue
        # Prefer obligations with few total branches; on a tie, prefer
        # materializing a new vertex, which also unlocks new cop moves.
        key=(s.bit_count(),(s&seed).bit_count(),j,s)
        if best is None or key<best: best=key
    if best is None: return None
    _,_,j,s=best
    return C[j],s,tuple((C[i],r) for i,r in queue)

D=tuple(range(4))
holes=[tuple(j for j in D if j!=i) for i in D]
pairs=list(cb(D,2))
def graph(code):
    return tuple(sum(1<<(j if i==v else i) for a,(i,j) in enumerate(pairs)
                     if v in (i,j) and code>>a&1) for v in D)
def perm(code,p):
    return sum(((code>>pairs.index(tuple(sorted((p[i],p[j])))))&1)<<a for a,(i,j) in enumerate(pairs))

start=time.monotonic()
for d,center in [(15,1),(30,0),(7,0),(31,0),(63,0)]:
    stab=[p for p in permutations(D) if perm(d,p)==d and p[center]==center]
    for e in range(64):
        H=graph(e)
        if H[center]!=(15^(1<<center)) or e!=min(perm(e,p) for p in stab): continue
        g=graph(d)
        for i in D: g=add(g,(1<<i)|((H[i]&((1<<i)-1))<<4))
        if p6(g):
            print("root",d,center,e,"P6",flush=True)
            continue
        stack=[(g,tuple((holes[i],4+i) for i in D),0)]
        hist=Counter()
        depths=Counter()
        limits=Counter()
        budget=time.monotonic()+min(14,max(1,270-(time.monotonic()-start)))
        while stack and time.monotonic()<budget:
            gg,marks,depth=stack.pop()
            n=len(gg)
            if n>14 or depth>18:
                limits[n,depth]+=1
                continue
            depths[n]+=1
            T,N=arena(gg)
            C,J,M=moves(gg)
            S,rnd=solve(gg,N,C,J,M,marks)
            if S is None:
                hist["closed",rnd]+=1
                continue
            ob=obligation(gg,T,N,C,J,M,S,marks)
            if ob is None:
                hist["no split"]+=1
                continue
            c,s,known=ob
            hist["split",s.bit_count()]+=1
            for j in reversed(list(bits(s))):
                if j<n:
                    stack.append((gg,known+((c,j),),depth+1))
                else:
                    ng=add(gg,T[j-n])
                    assert not p6(ng)
                    stack.append((ng,known+((c,n),),depth+1))
        print("root",d,center,e,"nodes by order",sorted(depths.items()),
              "outcomes",sorted(hist.items()),"size/depth cut",sum(limits.values()),
              "time cut",len(stack),"elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>=270: break
    if time.monotonic()-start>=270: break
```
