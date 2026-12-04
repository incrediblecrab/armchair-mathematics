```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def base(t):
    es = list(combinations(range(t),2))
    labels = [(1<<i)|(1<<j) for i,j in es]
    A = tuple(sum(1<<j for j,y in enumerate(labels) if not x&y) for x in labels)
    return es,labels,A

def add(A,m):
    return tuple(v|(((m>>i)&1)<<len(A)) for i,v in enumerate(A))+(m,)

def path(A):
    def grow(p,left):
        z = A[p[-1]] & left
        if not z: return
        if len(p)==5: return p+(next(bits(z)),)
        rest = left & ~A[p[-1]]
        for x in bits(z):
            v = grow(p+(x,),rest)
            if v: return v
    for i in reversed(range(len(A))):
        v = grow((i,),((1<<len(A))-1)^(1<<i))
        if v: return v

def literals(t):
    es,L,H=base(t)
    h=len(H)
    full=(1<<h)-1
    # In a missed set F, x-y-z inducing P3 forces every w that makes
    # w-x-y-z an induced P4 into F (an opposite anchor misses all H).
    rules={}
    for x in range(h):
        for y in bits(H[x]):
            for z in bits(H[y]&~(H[x]|1<<x)):
                key=(1<<x)|(1<<y)|(1<<z)
                rules[key]=rules.get(key,0)|(H[x]&~(H[y]|H[z]|1<<z))
    rulelist=list(rules.items())
    @lru_cache(None)
    def close(S):
        while True:
            T=S
            for key,more in rulelist:
                if key&S==key: T|=more
            if T==S: return T
            S=T
    reps=[((0,3),(1,5),(2,3),(4,5)),
          ((0,1),(2,3),(0,4),(1,2),(3,4)),
          ((0,2),(1,4),(2,3),(0,4),(1,2),(3,4))]
    for hole in reps:
        hset=sum(1<<es.index(e) for e in hole)
        seeds={close(hset)}
        todo=list(seeds)
        while todo:
            S=todo.pop()
            for j in bits(full^S):
                T=close(S|1<<j)
                if T not in seeds:
                    seeds.add(T)
                    todo.append(T)
        hist=Counter()
        for S in seeds:
            u=0
            for j in bits(S): u|=L[j]
            clique=sum(1<<j for j,e in enumerate(L) if e&~u==0)
            hist[u.bit_count(),S==clique]+=1
        print("t",t,"hole",len(hole),"all closed supersets by "
              "(number of symbols, equals all pairs on them)",dict(sorted(hist.items())),
              flush=True)

def contact_tests(t):
    es,L,H=base(t)
    n=len(H)
    a,b=n,n+1
    H=add(add(H,0),1<<a)
    def trace(S):
        return sum(1<<j for j,v in enumerate(L) if v&S)
    anc=(1<<a)|(1<<b)
    def fmt(p):
        return tuple(es[j] if j<n else ('a','b','q','p')[j-n] for j in p)
    first=[]
    for s in range(1,t-4):
        S=(1<<s)-1
        for anchor in (1<<a,anc):
            P=path(add(H,trace(S)|anchor))
            first.append((s,anchor==anc,None if not P else fmt(P)))
    print("t",t,"one nonempty contact missing a hole: "
          "(symbol-set size, sees both anchors, P6 or None)",first,flush=True)
    stats=Counter()
    nonedges=[]
    witnesses={}
    for s in range(1,t-4):
        S=(1<<s)-1
        G=add(H,trace(S)|anc)
        for k in range(s,t-4):
            for c in range(max(0,s+k-t),s+1):
                T=((1<<c)-1)|(((1<<(k-c))-1)<<s)
                assert T.bit_count()==k
                for edge in (0,1):
                    A=add(G,trace(T)|anc|(edge<<(n+2)))
                    P=path(A)
                    case=('equal' if c==s==k else 'nested' if c==s else 'incomparable')
                    stats[case,edge,bool(P)]+=1
                    if not P and not edge: nonedges.append((s,k,c))
                    if P: witnesses.setdefault((case,edge),((s,k,c),fmt(P)))
    print("t",t,"pair orbits (set relation, contact edge, induced P6)",dict(sorted(stats.items())),
          "permitted nonedges (sizes,intersection)",nonedges,
          "sample paths",witnesses,flush=True)

for t in (7,8,9):
    literals(t)
    contact_tests(t)
```
