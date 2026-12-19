```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))

b1={}; b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]):h[i]|=1<<j;h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
def groups(u,cols,S):
    a=[u]
    for i in S:a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(a%(1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def connected(h,A):
    v=A&-A
    while True:
        w=v
        for i in bits(v):w|=h[i]&A
        if w==v:return v==A
        v=w

def core(h,req,s):
    n=len(h);T=traces(h);nt=len(T); U=(1<<nt)-1
    put=s.add_clause;top=nt
    def var():
        nonlocal top
        top+=1
        return top
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S)
        if k not in b2[0] and k not in b2[1]:continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in b2[e].get(k,()):f[a]|=g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]):ok[e][i]&=~v
    for i in range(nt):
        for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-i-1,-j-1])
    pin=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R=pin+[t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1]))]
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
    M=[{idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))} for c in C]
    full=(1<<(n+nt))-1
    W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    sv=[{r:var() for r in bits(w)} for w in W]
    for c,r in req:put([sv[idx[c]][r]])
    for row in sv:
        put(list(row.values()))
        for r,v in row.items():
            if r>=n:put([-v,r-n+1])
    for d,row in enumerate(sv):
        aux={}
        for c in M[d]:
            if c==d:continue
            for r,v in sv[c].items():
                a=W[d]&R[r]
                if a not in aux:
                    if a.bit_count()==1:aux[a]=row[a.bit_length()-1]
                    else:
                        aux[a]=var();put([-aux[a]]+[row[z] for z in bits(a)])
                put([-v,aux[a]])
    # Previously certified double-trace state exclusion.
    for j,c in enumerate(C):
        if len(set(c))!=3:continue
        A=mask(c)
        if any(h[i]&A for i in c):continue
        pp=[[i for i in range(n) if i not in c and h[i]&A==A^(1<<v)] for v in c]
        for B in product(*pp):
            b=mask(B)
            if any(h[i]&b for i in B):continue
            for r,v in sv[j].items():
                if ((h[r] if r<n else T[r-n])&b).bit_count()==2:put([-v])

    # Conditional on the research log's connected-domination exclusion.
    # Require witnesses not only for connected six-sets, but for connected
    # sets containing one arbitrary representative plus five known pins.
    # Independently, every pair of pins misses at least four actual vertices:
    # if it misses at most three, a third cop wins inside each component.
    demands=[]
    for size in (2,5,6):
        for S in cb(range(n),size):
            A=mask(S)
            outside=U
            for j in S:outside &= ~cols[j]
            missed=mask(i for i,a in enumerate(h) if not (a|1<<i)&A)
            if size==2:
                if missed.bit_count()<4:
                    # Only demand a new vertex, never four different types.
                    d=tuple(bits(outside))
                    put([i+1 for i in d]);demands.append((S,d))
            elif size==6:
                if not missed and connected(h,A):
                    d=tuple(bits(outside))
                    put([i+1 for i in d]);demands.append((S,d))
            else:
                for i,t in enumerate(T):
                    if missed&~t or not t&A:continue
                    if not connected(add(h,t),A|1<<n):continue
                    # A further vertex avoiding S and the chosen representative
                    # has to allow a NONEDGE to this representative. Another
                    # vertex of the same trace remains a valid possibility.
                    d=tuple(bits(outside&ok[0][i]))
                    put([-i-1]+[z+1 for z in d])
    # Track necessary winning states separately from pure existence demands.
    for c,r in req:
        for j in M[idx[c]]:
            a=W[j]&R[r]
            if a&((1<<n)-1):continue
            z=tuple(v-n for v in bits(a))
            demands.append((("state",C[j]),z))
    return T,sv,idx,demands

def node(h,req):
    with Solver(name='g4') as s:
        T,sv,idx,ds=core(h,req,s)
        if not s.solve():return False,None
        # Find a small exhaustive split, checking its literals against
        # the complete local SAT relaxation. No cutoff is applied to the
        # actual list of options in a selected split.
        best=None; cache={}
        for tag,D in sorted(ds,key=lambda z:(len(z[1]),str(z[0])))[:32]:
            state=tag[0]=="state"
            live=[]
            for i in D:
                lit=sv[idx[tag[1]]][len(h)+i] if state else i+1
                if lit not in cache:cache[lit]=s.solve(assumptions=[lit])
                if cache[lit]:live.append(T[i])
                if best and len(live)>len(best[1]):break
            else:
                if best is None or len(live)<len(best[1]):
                    best=(tag,tuple(live))
                if len(live)<=1:break
        return True,best

for y,z,c in [(0,164,(0,1,6)),(21,178,(0,2,3)),(21,242,(0,2,3))]:
    st=monotonic();h=add(add(add(cycle,42),64+y),z)
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7),(c,8)]
    stack=[(h,req,())]; counts=Counter(); frontier=[]
    while stack and monotonic()-st<75:
        h,q,trail=stack.pop()
        yes,b=node(h,q)
        if not yes:
            counts["closed"]+=1
            if len(trail)<=2:print("closed",y,z,trail,flush=True)
            continue
        tag,opts=b;counts[(len(trail),len(opts))]+=1
        if len(trail)<=1:
            print("branch",y,z,trail,"demand",tag,"options",opts,flush=True)
        if len(trail)>=4 or len(opts)>8:
            frontier.append((trail,tag,opts));continue
        for t in reversed(opts):
            q2=q+[(tag[1],len(h))] if tag[0]=="state" else q
            stack.append((add(h,t),q2,trail+(t,)))
    print("summary",y,z,dict(counts),"unresolved visited",len(frontier),
          "unvisited",len(stack),"example frontier",frontier[:1],
          "seconds",round(monotonic()-st,1),flush=True)
```
