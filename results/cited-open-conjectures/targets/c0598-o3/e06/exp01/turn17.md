```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import reduce
from operator import or_
import networkx as nx

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def augment(g,t):
    n=len(g)
    return tuple(v|(((t>>i)&1)<<n) for i,v in enumerate(g))+(t,)

def paths(g,k,first=False):
    f=(1<<len(g))-1
    def dfs(v,av,left):
        z=g[v]&av
        if left==1:
            return z.bit_count()
        t=0
        for w in bits(z):
            t+=dfs(w,av&~g[v],left-1)
            if first and t:
                break
        return t
    if first:
        return any(dfs(i,f^(1<<i),k-1) for i in range(len(g)))
    return sum(dfs(i,f^(1<<i),k-1) for i in range(len(g)))//2

def point(g,t):
    N=[v|1<<i for i,v in enumerate(g)]
    W=[((1<<len(g))-1)^v for v in N]
    while True:
        R=[sum(1<<i for i,h in enumerate(N)
               if (w&h).bit_count()>=2 and w&h&~t) for w in W]
        U=[w&reduce(int.__and__,(R[j] for j in bits(h))) for w,h in zip(W,N)]
        if W==U:
            return any(W)
        W=U

def fixed(g,k,A=(),B=()):
    n=len(g)
    N=[t|1<<i for i,t in enumerate(g)]
    f=(1<<n)-1
    C=[c for c in combinations_with_replacement(range(n),k)
       if (not A or set(c).intersection(A)) and (not B or set(c).intersection(B))]
    W=[f^reduce(or_,(N[i] for i in c),0) for c in C]
    # Generate legal unordered destinations from the individual cops' moves.
    from itertools import product
    index={c:i for i,c in enumerate(C)}
    L=[sorted({index[d] for p in product(*(bits(N[i]) for i in c))
               if (d:=tuple(sorted(p))) in index}) for c in C]
    hist=[]
    while True:
        hist.append((sum(x.bit_count() for x in W),sum(bool(x) for x in W)))
        R=[reduce(or_,(N[i] for i in bits(w)),0) for w in W]
        U=[w&reduce(int.__and__,(R[j] for j in ls)) for w,ls in zip(W,L)]
        if W==U:
            return len(C),hist
        W=U

def scan(name,g):
    q=len(g)
    f=(1<<q)-1
    assert paths(g,6)==0
    G=nx.Graph()
    G.add_nodes_from(range(q))
    G.add_edges_from((i,j) for i,t in enumerate(g) for j in bits(t) if i<j)
    autos=[]
    for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        autos.append(tuple(sum(1<<p[i] for i in bits(t)) for t in range(f+1)))
    live=[point(g,t) for t in range(f+1)]
    S=[t for t in range(f+1) if live[t] and not paths(augment(g,t),6,True)]
    I={t:i for i,t in enumerate(S)}
    single={t:augment(g,t) for t in S}
    allowed={}
    for t in S:
        allowed[t]={u for u in S if live[t|u] and
                    not paths(augment(single[t],u|1<<q),6,True)}
    totals=Counter()
    first={}
    for a_len,b_len in ((1,3),(2,2)):
        seen=set()
        for a in combinations(S,a_len):
            options=sorted(set.intersection(*(allowed[t] for t in a)))
            for b in combinations(options,b_len):
                d=a+b
                if reduce(or_,d,0)!=f:
                    continue
                # With only four guards, deleting any nonsingleton-side
                # vertex leaves a legal three-cop opening, which must miss Q.
                if any(reduce(or_,d[:i]+d[i+1:],0)==f for i in range(4)
                       if (a_len if i<a_len else b_len)>1):
                    continue
                if (a,b) in seen:
                    continue
                orb=set()
                for p in autos:
                    aa=tuple(sorted(p[t] for t in a))
                    bb=tuple(sorted(p[t] for t in b))
                    orb.add((aa,bb))
                    if a_len==b_len:
                        orb.add((bb,aa))
                seen.update(orb)
                totals[a_len,"templates"]+=1
                A=tuple(range(q,q+a_len))
                B=tuple(range(q+a_len,q+4))
                E=list(combinations(A,2))+list(combinations(B,2))
                for m in range(1<<len(E)):
                    h=g
                    for i,t in enumerate(d):
                        v=q+i
                        u=t | (sum(1<<j for j in A) if v in B else 0)
                        u|=sum(1<<x for j,(x,y) in enumerate(E) if y==v and m>>j&1)
                        h=augment(h,u)
                    if paths(h,6,True):
                        continue
                    op,hist=fixed(h,3,A,B)
                    tag="restricted evasion" if hist[-1][1]==op else "restricted capture"
                    totals[a_len,tag]+=1
                    if tag=="restricted evasion" and (a_len,tag) not in first:
                        first[a_len,tag]=(a,b,m,paths(h,5),paths(h,6),op,hist,
                                          fixed(h,3),fixed(h,2))
    print(name,"core automorphisms",len(autos),"eligible traces",len(S),
          "order",q+4,"canonical-template counts and completion outcomes",
          sorted(totals.items()),"first evaders",first,flush=True)

for name,g in [
    ("eight-a",(74,21,138,37,98,152,145,100)),
    ("eight-b",(98,133,74,148,104,145,21,42)),
    ("eight-c",(186,185,248,87,79,199,188,103))]:
    scan(name,g)
```
