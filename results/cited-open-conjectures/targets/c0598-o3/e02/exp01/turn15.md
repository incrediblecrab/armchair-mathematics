```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def core(n, missing=()):
    V = [e for e in combinations(range(n), 2) if e not in missing]
    H = tuple(sum(1 << j for j,w in enumerate(V) if not set(v) & set(w)) for v in V)
    return V,H

def walks(H,k,starts=None):
    def dfs(P,blocked):
        if len(P)==k:
            yield P
        else:
            v=P[-1]
            for w in bits(H[v] & ~blocked):
                yield from dfs(P+(w,),blocked|H[v]|(1<<v))
    for i in range(len(H)) if starts is None else starts:
        yield from dfs((i,),0)

def closed_models(n,rules):
    clauses=[[a+1]+[-j-1 for j in bits(t)] for a,t in sorted(rules)]
    result=set()
    with Solver(name="g3",bootstrap_with=clauses) as sol:
        while sol.solve():
            m=sol.get_model()
            assert len(m)==n
            result.add(sum(1<<(i-1) for i in m if i>0))
            sol.add_clause([-i for i in m])
    return result

def family(V,n):
    out=set()
    def subsets(I):
        I=list(I)
        for k in range(len(I)+1):
            for T in combinations(I,k):
                out.add(sum(1<<i for i in T))
    for W in combinations(range(n),4):
        subsets(i for i,v in enumerate(V) if set(v)<=set(W))
    for a in range(n):
        subsets(i for i,v in enumerate(V) if a in v)
    def matching(rest,M):
        if not rest:
            out.add(M)
            return
        a,*tail=rest
        matching(tail,M)
        for b in tail:
            matching([c for c in tail if c!=b],M|(1<<V.index((a,b))))
    matching(list(range(n)),0)
    for k in range(5,n+1):
        for W in combinations(range(n),k):
            out.add(sum(1<<i for i,v in enumerate(V) if set(v)<=set(W)))
    return out

def closure(B,rules):
    hist=[B]
    while True:
        new=B
        for a,t in rules:
            if not t&~B:
                new |= 1<<a
        if new==B:
            return hist
        hist.append(new)
        B=new

for n in (5,6,7,8):
    V,H=core(n)
    U=(1<<len(V))-1
    rules={(a,(1<<b)|(1<<c)|(1<<d)) for a,b,c,d in walks(H,4)}
    models=closed_models(len(V),rules)
    predicted=family(V,n)
    assert models==predicted
    if n==5:
        B=sum(1<<V.index(v) for v in ((0,1),(0,2),(3,4)))
        h=closure(B,rules)
        assert h[-1]==U
        print("Five-label forcing certificate, successive sets of newly forced edges:",
              [[V[j] for j in bits(z & ~(h[i-1] if i else 0))] for i,z in enumerate(h)])
    stars={sum(1<<j for j,v in enumerate(V) if a in v) for a in range(n)}
    cnt=Counter()
    for B in models-{U}:
        if U^B in stars:
            cnt["full star trace"]+=1
        elif any(not B&~(a|(1<<i)) for i,a in enumerate(H)):
            cnt["root and one pair dominate K"]+=1
        elif all(not H[i]&B for i in bits(B)):
            cnt["B independent in K"]+=1
        elif all(not (B^(1<<i))&~H[i] for i in bits(B)):
            cnt["B clique in K"]+=1
        else:
            # At five labels a four-label support need not have TWO
            # unused labels. These traces already had an exact game test.
            assert n==5
            cnt["five-label exception to elementary filters"]+=1
    print(n,"labels: all closed sets",len(models),
          "nonempty trace classification",dict(cnt),flush=True)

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
          starts.bit_count(),"safe start types;",replies,"safe replies",flush=True)

# Directly check the one-round invariant for the smallest rooted failure,
# without a game solver or path-generation routine.
V,K=core(6,((0,3),(1,4),(2,5)))
n=len(K)
S=sum(1<<i for i,v in enumerate(V) if 0 in v)
J=attach(K,S)
N=[a|(1<<i) for i,a in enumerate(J)]
F=(1<<n)-1
states=trans=0
opening=Counter()
minreply=n
for a in range(n+1):
    for b in range(n+1):
        safe=F&~(N[a]|N[b])
        states+=safe.bit_count()
        opening[safe.bit_count()]+=1
        for r in bits(safe):
            for c in bits(N[a]):
                for d in bits(N[b]):
                    replies=(N[r]&F)&~(N[c]|N[d])
                    minreply=min(minreply,replies.bit_count())
                    trans+=1
assert min(opening)>0 and minreply>0
print("13-vertex witness: closed restricted states",states,
      "state/joint-move obligations",trans,"minimum safe replies",minreply,
      "ordered opening histogram",dict(sorted(opening.items())))
```
