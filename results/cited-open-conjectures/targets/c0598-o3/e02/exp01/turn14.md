```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def core(n):
    V = list(combinations(range(n),2))
    H = tuple(sum(1<<j for j,w in enumerate(V) if not set(v)&set(w)) for v in V)
    return V,H

def walks(H,k):
    def dfs(P,blocked):
        if len(P)==k:
            yield P
        else:
            v=P[-1]
            for w in bits(H[v]&~blocked):
                yield from dfs(P+(w,),blocked|H[v]|(1<<v))
    for i in range(len(H)):
        yield from dfs((i,),0)

def all_closed(V,H):
    # B is the edge set on the underlying labels consisting of the
    # pair-vertices that miss x. For every induced a-b-c-d,
    # membership of b,c,d in B forces membership of a.
    clauses={(a+1,)+tuple(sorted((-b-1,-c-1,-d-1)))
             for a,b,c,d in walks(H,4)}
    out=set()
    with Solver(name='g3',bootstrap_with=sorted(clauses)) as sol:
        while sol.solve():
            model=sol.get_model()
            B=sum(1<<(i-1) for i in model if i>0)
            out.add(B)
            sol.add_clause([-i for i in model])
    return out

def family(V,n):
    groups={}
    def add(T,kind):
        B=sum(1<<i for i in T)
        groups.setdefault(B,set()).add(kind)
    for W in combinations(range(n),4):
        I=[i for i,v in enumerate(V) if set(v)<=set(W)]
        for j in range(len(I)+1):
            for T in combinations(I,j):
                add(T,"support<=4")
    for h in range(n):
        I=[i for i,v in enumerate(V) if h in v]
        for j in range(len(I)+1):
            for T in combinations(I,j):
                add(T,"star subset")
    def match(rest,T):
        if not rest:
            add(T,"matching")
            return
        a,*tail=rest
        match(tail,T)
        for b in tail:
            match([c for c in tail if c!=b],T+[V.index((a,b))])
    match(list(range(n)),[])
    for j in range(5,n+1):
        for W in combinations(range(n),j):
            add([i for i,v in enumerate(V) if set(v)<=set(W)],"clique on support")
    return groups

for n in (5,6,7,8):
    V,H=core(n)
    closed=all_closed(V,H)
    predicted=family(V,n)
    assert closed==set(predicted)
    U=(1<<len(V))-1
    stars={sum(1<<j for j,w in enumerate(V) if i in w) for i in range(n)}
    cnt=Counter()
    for B in closed-{U}:
        if U^B in stars:
            cnt["full star trace"]+=1
        elif any(not B&~(a|(1<<i)) for i,a in enumerate(H)):
            cnt["x and one pair dominate K"]+=1
        elif all(not H[i]&B for i in bits(B)):
            cnt["guard x; robber frozen in independent B"]+=1
        elif all(not (B^(1<<i))&~H[i] for i in bits(B)):
            cnt["guard x; robber restricted to clique B"]+=1
        else:
            raise AssertionError((n,B,predicted[B]))
    print("labels",n,"closed B including full/empty",len(closed),
          "classified nonempty traces:",dict(cnt),flush=True)
    if n==5:
        wedge_edge=sum(1<<V.index(t) for t in ((0,1),(0,2),(3,4)))
        forced=[s for s in closed if s&wedge_edge==wedge_edge]
        assert forced==[U]
        print("Five-label forcing certificate: B containing 01,02,34:",
              [list(V[i] for i in bits(s)) for s in forced])

def attach(H,S):
    n=len(H)
    return tuple(a|(((S>>i)&1)<<n) for i,a in enumerate(H))+(S,)

V,H=core(6)
m=len(V)
S=[sum(1<<j for j,w in enumerate(V) if i in w) for i in range(6)]
for name,Y in [('distinct stars',S[1]),('empty and star',0),('same star',S[0])]:
    for e in (0,1):
        G=attach(attach(attach(H,S[0]),Y|(e<<m)),3<<m)
        labels=V+['x0','y','v']
        P=list(walks(G,6))
        print(name,"xy",e,"ordered P6 count",len(P),
              "witness",[labels[i] for i in P[0]] if P else None)

# Check a common two-turn schedule in the worst case: every star type
# and an empty type exist, every boundary-boundary robber move is allowed,
# no intra-type boundary capture credit is used. Removing types other than
# the selected type 0 or changing multiplicities cannot invalidate it.
for n in (6,7,8,11,13):
    V,H=core(n)
    m=len(V)
    T=[sum(1<<j for j,w in enumerate(V) if h in w) for h in range(n)]+[0]
    B=((1<<len(T))-1)<<m
    v=m+len(T)
    U=(1<<(v+1))-1
    R=[a|(1<<i)|sum(1<<(m+h) for h,t in enumerate(T) if t>>i&1)
       for i,a in enumerate(H)]+[t|B|(1<<v) for t in T]+[B|(1<<v)]
    p,q,r=[V.index(t) for t in ((0,1),(2,3),(4,5))]
    x=m
    assert R[p]>>x&1 and H[q]>>p&1
    near_x=T[0]|(B^(1<<x))|(1<<v)
    starts=U&~(R[p]|R[q]|R[r])
    after=R[p]|R[r]|near_x
    replies=sum((R[s]&~after).bit_count() for s in bits(starts))
    assert not starts&((1<<m)-1) and not replies
    print("labels",n,"matching opening 01,23,45 -> x0,01,45:",
          starts.bit_count(),"non-immediately-captured start types;",
          replies,"safe replies",flush=True)
```
