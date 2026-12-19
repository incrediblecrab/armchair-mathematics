```python
from itertools import combinations
from collections import Counter

# Test when the release has a structural certificate: H is a whole component
# of G-Q and a,b miss H. A Q-contact w of H has an opposite anchor z adjacent
# to w and anticomplete to H. If v0-v1-v2-v3 is induced in H and w misses
# v1,v2,v3, w must miss v0 too: otherwise z,w,v0,v1,v2,v3 induces P6.
# Close each residual hole under this implication. If it spans H, w cannot
# miss that hole. If all holes span, H-N[w] is chordal; keeping w and its
# opposite anchor guards Q, so the released cop clears the robber's component.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def close(A,S):
    full=(1<<len(A))-1
    levels=[S.bit_count()]
    while True:
        T=S
        for u in bits(S):
            for v in bits(A[u]&S):
                for w in bits(A[v]&S&~(A[u]|(1<<u))):
                    T |= A[u]&~(A[v]|A[w]|(1<<w))
        T &= full
        if T==S: return T,tuple(levels)
        assert T&S==S
        S=T
        levels.append(S.bit_count())

def hole(A,p):
    return (len(set(p))==len(p) and
            all(bool(A[p[i]]>>p[j]&1)==(j-i in (1,len(p)-1))
                for i,j in combinations(range(len(p)),2)))

def induced_p6(A):
    def grow(x,rem,d):
        nxt=A[x]&rem
        if d==5: return bool(nxt)
        return any(grow(y,rem&~A[x],d+1) for y in bits(nxt))
    return any(grow(x,((1<<len(A))-1)^(1<<x),1) for x in range(len(A)))

def cayley():
    S=(1,2,4,8,15)
    A=[sum(1<<(x^s) for s in S) for x in range(16)]
    assert not induced_p6(A)
    out=Counter()
    examples={}
    for k in (4,5,6):
        for vs in combinations(range(16),k):
            B=sum(1<<i for i in vs)
            if not all((A[i]&B).bit_count()==2 for i in vs): continue
            V=1<<vs[0]
            while True:
                Z=V
                for i in bits(V): Z|=A[i]&B
                if Z==V: break
                V=Z
            if V!=B: continue
            T,L=close(A,B)
            out[k,L]+=1
            examples.setdefault((k,L),(vs,tuple(bits(T))))
    print("Clebsch: (hole order, synchronous closure sizes): multiplicity",
          dict(sorted(out.items())),"nonspanning representatives",
          {k:v for k,v in examples.items() if k[1][-1]<16},flush=True)

# Generate KG(t,2) hole orbits via their incidence on the underlying symbols.
# A symbol records the bit set of cycle positions whose pair contains it.
# The sorted list is a complete invariant under symbol renaming. Canonicalize
# also under rotation and reflection, but only after closing the cycle.
def support(p):
    return tuple(sorted(sum(1<<j for j,e in enumerate(p) if i in e)
                        for i in set().union(*map(set,p))))
def necklace(p):
    return min(support(q[j:]+q[:j]) for q in (p,p[::-1]) for j in range(len(q)))
def pairs_from(sig):
    h=max(sig).bit_length()
    return tuple(tuple(i for i,s in enumerate(sig) if s>>j&1) for j in range(h))

def kg_orbits():
    found=set()
    seen=set()
    def grow(p,k):
        sig=support(p)
        if sig in seen: return
        seen.add(sig)
        for e in combinations(range(k+2),2):
            if k+1 in e and k not in e: continue
            if e in p or not set(e).isdisjoint(p[-1]): continue
            if any(set(e).isdisjoint(f) for f in p[1:-1]): continue
            q=p+(e,)
            if set(e).isdisjoint(p[0]):
                if len(q)>=4: found.add(necklace(q))
            elif len(q)<6:
                grow(q,max(k,1+max(e)))
    grow(((0,1),(2,3)),4)
    return sorted(found,key=lambda z:(max(z).bit_length(),len(z),z))

def kg(t):
    es=list(combinations(range(t),2))
    A=[sum(1<<j for j,f in enumerate(es) if set(e).isdisjoint(f)) for e in es]
    return es,A

def kg_test():
    reps=kg_orbits()
    print("Kneser hole orbits by (order,symbol count)",
          dict(sorted(Counter((max(s).bit_length(),len(s)) for s in reps).items())),flush=True)
    bysize={}
    failures={}
    for t in range(7,15):
        es,A=kg(t)
        counts=Counter()
        for sig in reps:
            if len(sig)>t: continue
            p=tuple(es.index(e) for e in pairs_from(sig))
            assert hole(A,p)
            T,L=close(A,sum(1<<j for j in p))
            counts[len(p),len(L)-1,T.bit_count()==len(A)]+=1
            if T.bit_count()!=len(A):
                failures.setdefault((len(p),len(sig),t),(pairs_from(sig),L,
                      tuple(es[j] for j in bits(((1<<len(A))-1)^T))[:12]))
        bysize[t]=dict(sorted(counts.items()))
    print("Kneser, t -> (hole order, closure rounds, spans): orbit counts",bysize,
          "nonspanning examples",failures,flush=True)
    # Every hole and any prescribed target pair in KG(t,2) use at most
    # 6*2+2=14 symbols. For t>14, a spanning result at t=14 lifts by
    # doing the implications inside an induced KG(14,2) containing both.

cayley()
kg_test()
```
