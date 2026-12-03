```python
from itertools import combinations
from functools import reduce
from operator import or_
from collections import Counter

def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x^=b

def bank(m,drop=False):
    P=[p for p in combinations(range(m),2)
       if not drop or p not in ((0,1),(2,3),(4,5))]
    return [sum(1<<j for j,y in enumerate(P) if not set(x).intersection(y)) for x in P],P

def build(core,a,b,mask):
    q=len(core)
    A=list(range(q,q+len(a)))
    B=list(range(q+len(a),q+len(a)+len(b)))
    g=core[:]+list(a)+list(b)
    for i in A+B:
        for v in bits(g[i]):
            g[v]|=1<<i
    def add(i,j):
        g[i]|=1<<j
        g[j]|=1<<i
    for i in A:
        for j in B:
            add(i,j)
    E=list(combinations(A,2))+list(combinations(B,2))
    for k in bits(mask):
        add(*E[k])
    return g,A,B

def outside_traces(g,q):
    # For z in a DIFFERENT component of G-D, every Q vertex is a
    # nonneighbor. An induced P6 through z minus z is one or two paths
    # with a marked end in D on each. Return every possible nonempty
    # N(z) intersect D, not just the inclusion-minimal traces.
    n=len(g)
    f=(1<<n)-1
    N=[t|1<<i for i,t in enumerate(g)]
    pieces=[[(0,0,0)]]+[[] for _ in range(5)]
    def dfs(x,u,b,r,av,k):
        pieces[k].append((u,b,r))
        if k<5:
            for y in bits(av&g[x]):
                dfs(y,u|1<<y,b|N[y],r,av&~N[x],k+1)
    for i in range(q,n):
        dfs(i,1<<i,N[i],1<<i,f^(1<<i),1)
    forbidden={(u>>q,r>>q) for u,_,r in pieces[5]}
    for k in (1,2):
        for u,b,r in pieces[k]:
            for v,_,s in pieces[5-k]:
                if not b&v:
                    forbidden.add(((u|v)>>q,(r|s)>>q))
    return [t for t in range(1,1<<(n-q))
            if all(t&u!=r for u,r in forbidden)]

def p6(g):
    def dfs(p,av):
        v=p[-1]
        xs=av&g[v]
        if len(p)==5:
            if xs:
                return p+((xs&-xs).bit_length()-1,)
        else:
            for w in bits(xs):
                z=dfs(p+(w,),av&~g[v])
                if z:
                    return z
    for v in range(len(g)):
        z=dfs((v,),((1<<len(g))-1)^(1<<v))
        if z:
            return z

def ext(g,q,T):
    h=g[:]
    for t in T:
        i=len(h)
        h.append(t<<q)
        for v in bits(t<<q):
            h[v]|=1<<i
    return h

def placements(g,q,T):
    n=len(g)
    f=(1<<n)-1
    N=[v|1<<i for i,v in enumerate(g)]
    best={}
    D=f^((1<<q)-1)
    for k in range(1,5):
        for c in combinations(range(n),k):
            if reduce(or_,(N[i] for i in c),0)!=f:
                continue
            U=sum(1<<i for i in c)
            if not all((U>>q)&t for t in T):
                continue
            seen=1<<c[0]
            for _ in range(k-1):
                seen=reduce(or_,(N[i] for i in bits(seen)),seen)&U
            best.setdefault("dom",c)
            if seen==U:
                best.setdefault("connected_dom",c)
            # If available, this placement dominates uniformly, but does
            # not violate the guard restriction for this specified split.
        if len(best)==2:
            break
    return best

def run(name,core,a,b,mask):
    g,A,B=build(core,a,b,mask)
    q=len(core)
    assert not p6(g)
    T=outside_traces(g,q)
    mins=[t for t in T if not any(s!=t and s&t==s for s in T)]
    assert all(any(s&t==s for s in mins) for t in T)
    if len(A)+len(B)<=6:
        assert T==[t for t in range(1,1<<(len(A)+len(B))) if not p6(ext(g,q,[t]))]
    # If a placement hits every individually possible outside trace it
    # dominates arbitrary other components, with arbitrary edges there.
    best=placements(g,q,mins)
    witness=p6(ext(g,q,mins))
    print(name,"Q,D",q,len(A)+len(B),"all outside traces",len(T),
          "weight histogram",sorted(Counter(t.bit_count() for t in T).items()),
          "minimal traces",mins,"universal placements through size four",best,
          "P6 in simultaneous independent minimal-trace extension",witness,flush=True)

rook=[sum(1<<j for j in range(9) if i!=j and
          (i//3==j//3 or i%3==j%3)) for i in range(9)]
run("rook independent",rook,(84,161,266),(0,),0)
run("eight-b",[98,133,74,148,104,145,21,42],(9,18,36,192),(0,),63)
g,_=bank(6,True)
run("12 blank",g,(15,240,1348,2696),(0,),63)
run("12 nonblank",g,(51,),(60,243,819,3123),63)
g,_=bank(6)
run("15 blank",g,(31,481,3618,12868,21640),(0,),1023)
run("15 nonblank, private star",g,(615,1195,6451),(28707,),0)
run("15 nonblank, other star",g,(5872,5902,32257),(5905,),0)
for s,t in ((6,6),(6,7)):
    L,lp=bank(s)
    R,rp=bank(t)
    l,r=len(L),len(R)
    g=[v|(((1<<r)-1)<<l) for v in L]+[(v<<l)|((1<<l)-1) for v in R]
    a=tuple(sum(1<<i for i,p in enumerate(lp) if x in p) for x in range(s-1))
    b=tuple(sum(1<<(l+i) for i,p in enumerate(rp) if x in p) for x in range(t-1))
    e=(s-1)*(s-2)//2+(t-1)*(t-2)//2
    run("two banks "+str((s,t)),g,a,b,(1<<e)-1)
```
