```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def M(z): return sum(1<<j for j in z)
def U(z): return reduce(or_,z,0)

# Delete vertex {3,4} of KG(5,2). Enumerate representations from scratch,
# including ones that cannot be extended to a representation of Petersen.
E=list(cb(range(5),2))[:-1]
n=len(E)
N=tuple(M(j for j,f in enumerate(E) if not set(e)&set(f)) for e in E)
D=[(a,b) for a,b in cb(range(n),2) if not N[a]>>b&1]
inc=[M(j for j,e in enumerate(D) if i in e) for i in range(n)]
cols=[c for k in (4,3,2) for c in cb(range(n),k) if all(e in D for e in cb(c,2))]
cv=[M(j for j,(a,b) in enumerate(D) if a in c and b in c) for c in cols]
opt=[[i for i,v in enumerate(cv) if v>>j&1] for j in range(len(D))]
aut=[]
for p in permutations(range(n)):
    if all(bool(N[i]>>j&1)==bool(N[p[i]]>>p[j]&1) for i,j in cb(range(n),2)):
        aut.append([1<<(2*cols.index(tuple(sorted(p[i] for i in c)))) for c in cols])
seen=set(); reps=[]; weighted=[]; leaves=0
def extras(lo,r,ok,z,code):
    global leaves
    leaves+=1
    if code not in seen:
        cnt=Counter(z); orbit={sum(q[i]*v for i,v in cnt.items()) for q in aut}
        assert not orbit&seen
        seen.update(orbit)
        K=[M(cols[i]) for i in z]+[1<<i for i,a in enumerate(r) for _ in range(a)]
        S=tuple(M(a for a,c in enumerate(K) if c>>i&1) for i in range(n))
        assert len(set(S))==n and all(s.bit_count()==3 for s in S)
        assert tuple(M(j for j,t in enumerate(S) if not s&t) for s in S)==N
        reps.append(S); weighted.append(len(orbit))
    for i in range(lo,len(cols)):
        if ok>>i&1 and all(r[a] for a in cols[i]):
            rr=r.copy()
            for a in cols[i]:rr[a]-=1
            extras(i,rr,ok,z+[i],code+(1<<(2*i)))
def cover(m,r,ok,z,code):
    if not m: extras(0,r,ok,z,code); return
    if any(not t and m&h for t,h in zip(r,inc)):return
    possible={i for i in bits(ok) if m&cv[i] and all(r[a] and (r[a]>1 or not inc[a]&m&~cv[i]) for a in cols[i])}
    for i in min(([i for i in opt[j] if i in possible] for j in bits(m)),key=len):
        rr=r.copy()
        for a in cols[i]:rr[a]-=1
        cover(m&~cv[i],rr,ok,z+[i],code+(1<<(2*i)));ok^=1<<i
cover((1<<len(D))-1,[3]*n,(1<<len(cols))-1,[],0)
assert len(seen)==leaves==sum(weighted)
print("Petersen-v automorphisms",len(aut),"fixed-row representations",leaves,"orbits",len(reps),
      "by label count",sorted(Counter(U(s).bit_count() for s in reps).items()),flush=True)

# Precompute the exact tests on one or two new representatives, indexed
# by their adjacency masks to the seed. Pair representatives are disjoint.
H=[set() for _ in range(6)];H[0].add((0,0,0))
def walk(i,v,p,h,d):
    assert d<6
    H[d].add((v,h,v|p|N[i]))
    for j in bits(N[i]&~(v|p)):walk(j,v|1<<j,p|N[i],h,d+1)
for i in range(n):walk(i,1<<i,0,1<<i,1)
one={(A|B,x|y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[5-a] if not h&B}
two={(A|B,x,y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[4-a] if not h&B}
# Use the earlier four-disjoint exclusion.
for i in range(n):
    for j in bits(N[i]):
        if i<j:
            v=(1<<i)|(1<<j);two.add((v,v,v))
valid=[not any(s&A==x for A,x in one) for s in range(1<<n)]
@lru_cache(None)
def edgeok(s,t):
    return not any((s&A==x and t&A==y) or (s&A==y and t&A==x) for A,x,y in two)

C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
cube=np.array([idx[tuple(sorted(c))] for c in product(range(n),repeat=3)]).reshape(n,n,n)
tri=tuple(np.array(z) for z in zip(*C))
nb=[list(bits(v|1<<i)) for i,v in enumerate(N)]
order=np.array(sum(nb,[])); offsets=np.cumsum([0]+[len(q) for q in nb[:-1]])

def game(S):
    L=list(bits(U(S))); T=[]; sig=[]; groups={}
    for k in range(4):
        for c in cb(L,k):
            t=M(c); s=M(i for i,z in enumerate(S) if not z&t)
            if valid[s]:
                groups[s]=groups.get(s,0)|1<<len(T);T.append(t);sig.append(s)
    cont={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
    sigmove={s:U(v for y,v in groups.items() if edgeok(min(s,y),max(s,y))) for s in groups}
    move=[(1<<j)|(sigmove[s]&~U(cont[i] for i in bits(t))) for j,(s,t) in enumerate(zip(sig,T))]
    seed=M(T.index(s) for s in S)
    safe=[M(j for j,t in enumerate(T) if t!=z and t&z) for z in S]
    F=[safe[a]&safe[b]&safe[c] for a,b,c in C]; h=[]
    while True:
        h.append((sum(x.bit_count() for x in F),sum(bool(x) for x in F)))
        if not all(F):return "game",len(T),h
        ex={v:U(move[j] for j in bits(v)) for v in set(F)}
        X=np.array([ex[v] for v in F],dtype=object)[cube]
        for a in range(3):X=np.bitwise_and.reduceat(X.take(order,axis=a),offsets,axis=a)
        G=[x&y for x,y in zip(F,X[tri].tolist())]
        if G==F:break
        F=G

    # For any seed edge, every residual trace has at least two seed labels.
    # Enumerate its possible holes exactly, including repeated partial traces
    # and identification of a full trace with an existing seed vertex.
    def p6(A):
        def step(i,available,d):
            nxt=A[i]&available
            if d==5:return bool(nxt)
            child=available&~(A[i]|1<<i)
            return any(step(j,child&~(1<<j),d+1) for j in bits(nxt))
        allv=(1<<len(A))-1
        return any(step(i,allv^(1<<i),1) for i in range(len(A)))
    @lru_cache(None)
    def induced_ok(cyc):
        k=len(cyc); Q=list(N)
        for i,s in enumerate(cyc):
            Q.append(s|1<<(n+(i-1)%k)|1<<(n+(i+1)%k))
            for a in bits(s):Q[a]|=1<<(n+i)
        # When a rim vertex is in the seed this duplicates it as a false twin.
        return not p6(Q)
    def possible(seq):
        Z=[T[i] for i in seq]; k=len(Z); eq=list(range(k))
        for i,j in cb(range(k),2):
            if j-i not in (1,k-1) and not Z[i]&Z[j]:
                if Z[i].bit_count()!=2 or Z[j].bit_count()!=2:return False
                x,y=eq[i],eq[j];eq=[x if v==y else v for v in eq]
        for i,j in cb(range(k),2):
            if Z[i]==Z[j] and (Z[i].bit_count()==3 or eq[i]==eq[j]):return False
            if j-i in (1,k-1) and eq[i]==eq[j]:return False
        return induced_ok(tuple(sig[i] for i in seq))
    def hole(R):
        # Edge pairs use exact pair filtering. A potential nonedge can reuse
        # a fresh label only when both traces have size two.
        short=M(j for j in bits(R) if T[j].bit_count()==2)
        non={j:(R&U(cont[a] for a in bits(T[j])))|(short if short>>j&1 else 0) for j in bits(R)}
        def dfs(seq,lower,chords):
            last=seq[-1]
            cand=R&move[last]&~(1<<last)&lower&chords
            if len(seq)>=3:
                for j in bits(cand&move[seq[0]]&~(1<<seq[0])):
                    if possible(seq+(j,)):return True
            if len(seq)==5:return False
            if len(seq)>=2:cand&=non[seq[0]]
            nc=chords if len(seq)==1 else chords&non[last]
            return any(dfs(seq+(j,),lower,nc) for j in bits(cand))
        return any(dfs((j,),~((1<<j)-1),R) for j in bits(R))
    for R in sorted({safe[i]&safe[j] for i in range(n) for j in bits(N[i]) if j>i},key=int.bit_count):
        if not hole(R):return "no residual hole",len(T),h
    return "open",len(T),h

start=monotonic(); out=Counter(); weightedout=Counter(); examples={}; done=0
for i in sorted(range(len(reps)),key=lambda i:(-U(reps[i]).bit_count(),reps[i])):
    if monotonic()-start>248:break
    S=reps[i]; why,t,h=game(S); key=(U(S).bit_count(),why)
    out[key]+=1; weightedout[why]+=weighted[i];done+=1
    if why not in examples:examples[why]=(S,t,h)
print("tested",done,"of",len(reps),"counts",sorted(out.items()),"fixed-row counts",dict(weightedout),
      "examples (masks,traces,(states,nonempty) by round)",examples,
      "seconds",round(monotonic()-start,2),flush=True)
```
