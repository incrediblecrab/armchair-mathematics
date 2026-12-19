```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter, defaultdict

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

def path(A):
    def go(v,rest,k):
        if k==6: return True
        return any(go(w,rest&~A[v]&~(1<<v),k+1) for w in bits(A[v]&rest))
    f=(1<<len(A))-1
    return any(go(i,f^(1<<i),1) for i in range(len(A)))

def is_path6(A):
    if sorted(x.bit_count() for x in A)!=[1,1,2,2,2,2]: return False
    s=1
    for _ in range(5):
        for i in tuple(bits(s)): s|=A[i]
    return s==63

def compress(x,I):
    return sum(((x>>i)&1)<<j for j,i in enumerate(I))

@lru_cache(None)
def bad4(F):
    return tuple(tuple(sum(1<<e for e in (0,1) if is_path6(add(add(F,x),y|(e<<4))))
                       for y in range(16)) for x in range(16))

def arena(H,anchor,d,n):
    h=len(H)
    assert not path(H)
    # A saturated known vertex has no new neighbors. A trace must hit the
    # original dominating anchor even after additional witnesses are adjoined.
    saturated=sum(1<<i for i,a in enumerate(H) if a.bit_count()>=d)
    rows=[m for m in range(1,1<<h) if m&anchor and not m&saturated
          and m.bit_count()<=d and not path(add(H,m))]
    u=h+len(rows)
    forced=list(H)+list(rows)
    for j,m in enumerate(rows,h):
        for i in bits(m): forced[i]|=1<<j
    # Forbid an outside edge whenever two exterior vertices and four known
    # vertices induce a P6 with that edge present. Pass covers identical traces.
    impossible=[0]*len(rows)
    for I in combinations(range(h),4):
        F=tuple(compress(H[i],I) for i in I)
        bad=bad4(F)
        groups=[0]*16
        projections=[compress(m,I) for m in rows]
        for j,y in enumerate(projections): groups[y]|=1<<j
        unions=[0]*16
        for x in set(projections):
            for y in range(16):
                if bad[x][y]&2: unions[x]|=groups[y]
        for j,x in enumerate(projections): impossible[j]|=unions[x]
    allrows=(1<<len(rows))-1
    N=[m|(1<<i) for i,m in enumerate(forced)]
    for j,m in enumerate(rows):
        if m.bit_count()<d and h+2<=n:
            # Even distinct traces cannot be joined at a known vertex's
            # expense if both traces require its last remaining degree slot.
            nomates=impossible[j]
            tight=m&sum(1<<i for i,a in enumerate(H) if a.bit_count()+1==d)
            for i in bits(tight): nomates|=forced[i]>>h
            N[h+j]|=(allrows&~nomates)<<h
    return rows,forced,N

@lru_cache(None)
def copmoves(H):
    triples=list(combinations_with_replacement(range(len(H)),3))
    ix={t:i for i,t in enumerate(triples)}
    moves=[tuple({ix[tuple(sorted(t))] for t in product(*(tuple(bits(H[v]|1<<v)) for v in C))})
           for C in triples]
    return triples,moves

def test(H,anchor,d=99,n=99):
    rows,F,N=arena(H,anchor,d,n)
    triples,moves=copmoves(H)
    f=(1<<len(N))-1
    known=(1<<len(H))-1
    S=[f&~(F[a]|F[b]|F[c]|1<<a|1<<b|1<<c) for a,b,c in triples]
    rounds=0
    while all(S):
        image={}
        for s in set(S):
            z=0
            for i in bits(s): z|=N[i]
            image[s]=z
        T=S[:]
        for i,ds in enumerate(moves):
            for j in ds:
                T[i]&=image[S[j]]
                if not T[i]: break
        if S==T: break
        S=T
        rounds+=1
    if not all(S): return 'win',rounds,triples[S.index(0)]
    # Any losing initial placement with no known safe state requires a new
    # vertex of one of these precise traces. This is a covering branch.
    cand=[(s.bit_count(),triples[i],tuple(rows[j] for j in bits(s>>len(H))))
          for i,s in enumerate(S) if not s&known]
    if not cand: return 'stalled',rounds,()
    best=min(cand)
    return 'branch',rounds,best

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
for d in (8,9,13):
    res=test(C,63,d,24)
    print("C6",d,res,flush=True)
    if res[0]=='branch':
        for m in res[2][2]:
            H=add(C,m)
            print("  required trace",m,test(H,63,d,24),flush=True)

# Independent biclique branch, all internal-edge patterns up to side
# permutations. Here start with small shapes; no C6 absence is assumed.
import networkx as nx
def sidegraphs(a):
    reps=[]
    for g in nx.graph_atlas_g():
        if len(g)==a:
            reps.append(tuple(sum(1<<j for j in g[i]) for i in range(a)))
    return reps
def join(A,B):
    a,b=len(A),len(B)
    return tuple(m|(((1<<b)-1)<<a) for m in A)+tuple((m<<a)|((1<<a)-1) for m in B)
for a,b in ((1,1),(1,2),(1,3),(2,2),(2,3),(3,3),(1,4),(1,5)):
    d=5 if (a,b)==(1,5) else 13
    out=Counter()
    examples={}
    for i,A in enumerate(sidegraphs(a)):
        for j,B in enumerate(sidegraphs(b)):
            if a==b and j<i: continue
            H=join(A,B)
            if max(m.bit_count() for m in H)>d or path(H): continue
            res=test(H,(1<<(a+b))-1,d,24)
            tag=(res[0],res[2][0] if res[0]=='branch' else res[1])
            out[tag]+=1
            examples.setdefault(tag,(H,res))
    print("biclique",a,b,"degree cap",d,"ledger",sorted(out.items()),
          "first branch",next((v for k,v in examples.items() if k[0]=='branch'),None),
          flush=True)

# Replayable order-24 degree-5 exclusion: R has at least 18 vertices for
# center degree <=5; its connected components each need at least ten, so
# at order 24 the 18-vertex R is connected. Every vertex of R is joined
# to a leaf, making its internal degree <=4. Enumerate both inner anchors.
for n in (22,23,24):
    for d in (4,5):
        valid=[(a,b) for a in range(1,d+1) for b in range(a,d+1)
               if a+b<=n and (d+1)*(a+b)-2*a*b>=n]
        print("capacity",n,d,"outer C6",2*(n-6)<=6*(d-2),"bicliques",valid)
r=18
print("R=18, cap 4, biclique witnesses",
      [(a,b) for a in range(1,5) for b in range(a,5) if 5*(a+b)-2*a*b>=r],
      "C6 required/available attachment edges",2*(r-6),6*(4-2))
```
