```python
from itertools import combinations as cb, permutations, combinations_with_replacement as cr, product
from functools import reduce
from operator import or_
from collections import Counter
from time import monotonic
import numpy as np

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def M(z): return sum(1<<i for i in z)
def U(z): return reduce(or_,z,0)

# Enumerate ALL triple representations of an induced Petersen seed, up to
# permutations of its ten vertices and renaming of labels. A label's column
# is a clique in the line graph of K5. The 30 line-graph edges must be covered,
# and every row must occur exactly three times, counting multiplicity.
E=list(cb(range(5),2))
P=[M(j for j,f in enumerate(E) if not set(e)&set(f)) for e in E]
D=[(i,j) for i,j in cb(range(10),2) if not P[i]>>j&1]
inc=[M(j for j,e in enumerate(D) if i in e) for i in range(10)]
col=[M(c) for k in (4,3,2) for c in cb(range(10),k)
     if all(not P[i]>>j&1 for i,j in cb(c,2))]
sup=[tuple(bits(v)) for v in col]
covers=[M(j for j,(a,b) in enumerate(D) if v>>a&1 and v>>b&1) for v in col]
options=[tuple(i for i,v in enumerate(covers) if v>>j&1) for j in range(len(D))]
perm=[]
for p in permutations(range(5)):
    row=[E.index(tuple(sorted((p[i],p[j])))) for i,j in E]
    perm.append([1<<(2*col.index(M(row[i] for i in c))) for c in sup])
unit=[1<<(2*i) for i in range(len(col))]
seen=set(); reps=[]; orders=Counter(); nleaf=0; start=monotonic()
def collect(chosen,rem,code):
    global nleaf
    nleaf+=1
    if code in seen:return
    occ=Counter(chosen)
    orbit={sum(q[i]*v for i,v in occ.items()) for q in perm}
    assert code in orbit and not orbit&seen
    seen.update(orbit)
    K=[col[i] for i in chosen]+[1<<i for i,r in enumerate(rem) for _ in range(r)]
    S=tuple(M(a for a,c in enumerate(K) if c>>i&1) for i in range(10))
    assert all(v.bit_count()==3 for v in S) and len(set(S))==10
    assert P==[M(j for j,t in enumerate(S) if not t&s) for s in S]
    reps.append(S); orders[len(K)]+=1

def extras(lo,rem,permitted,chosen,code):
    collect(chosen,rem,code)
    for i in range(lo,len(col)):
        if permitted>>i&1 and all(rem[a] for a in sup[i]):
            rr=list(rem)
            for a in sup[i]:rr[a]-=1
            extras(i,rr,permitted,chosen+[i],code+unit[i])

def cover(missing,rem,permitted,chosen,code):
    if not missing:
        extras(0,rem,permitted,chosen,code);return
    if any(not r and h&missing for r,h in zip(rem,inc)):return
    ok=[]
    for i in bits(permitted):
        if not covers[i]&missing:continue
        if all(rem[a] and (rem[a]>1 or not inc[a]&missing&~covers[i]) for a in sup[i]):ok.append(i)
    admiss=M(ok)
    L=min(([i for i in options[j] if admiss>>i&1] for j in bits(missing)),key=len)
    for i in L:
        rr=list(rem)
        for a in sup[i]:rr[a]-=1
        cover(missing&~covers[i],rr,permitted,chosen+[i],code+unit[i])
        permitted^=1<<i

cover((1<<len(D))-1,[3]*10,(1<<len(col))-1,[],0)
assert len(seen)==nleaf
print("Petersen representations: fixed-row",nleaf,"orbits",len(reps),
      "orbits by alphabet size",sorted(orders.items()),"seconds",round(monotonic()-start,2),flush=True)

# Seed-segment masks do not depend on the representation. For an adjacent
# pair of exterior representatives split a candidate P6 at their common edge.
H=[set() for _ in range(6)];H[0].add((0,0,0))
def walk(i,v,p,h,d):
    assert d<6
    H[d].add((v,h,v|p|P[i]))
    for j in bits(P[i]&~(v|p)):walk(j,v|1<<j,p|P[i],h,d+1)
for i in range(10):walk(i,1<<i,0,1<<i,1)
singles={(A|B,x|y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[5-a] if not h&B}
pairs={(A|B,x,y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[4-a] if not h&B}
C=list(cr(range(10),3)); idx={c:i for i,c in enumerate(C)}
cube=np.array([idx[tuple(sorted(c))] for c in product(range(10),repeat=3)]).reshape(10,10,10)
tri=tuple(np.array(z) for z in zip(*C))
nb=[list(bits(v|1<<i)) for i,v in enumerate(P)]
ordr=np.array(sum(nb,[])); offsets=np.cumsum([0]+[len(z) for z in nb[:-1]])

# Precompile the P6 tests by seed-neighborhood signature.
from functools import lru_cache
@lru_cache(None)
def valid(s):return all(s&A!=x for A,x in singles)
@lru_cache(None)
def edgeok(s,t):
    return not any((s&A==x and t&A==y) or (s&A==y and t&A==x) for A,x,y in pairs)

def game(S):
    L=list(bits(U(S)))
    T=[]; sig=[]; groups={}
    for k in range(4):
        for c in cb(L,k):
            t=M(c); s=M(i for i,z in enumerate(S) if not z&t)
            if not valid(s):continue
            groups[s]=groups.get(s,0)|1<<len(T); T.append(t); sig.append(s)
    full=(1<<len(T))-1
    contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
    sigmove={s:U(v for y,v in groups.items() if edgeok(s,y)) for s in groups}
    move=[(1<<j)|(sigmove[s]&~U(contain[i] for i in bits(t))) for j,(s,t) in enumerate(zip(sig,T))]
    safe=[M(j for j,t in enumerate(T) if t!=z and t&z) for z in S]
    F=[safe[a]&safe[b]&safe[c] for a,b,c in C]; h=[]
    while True:
        h.append((sum(x.bit_count() for x in F),sum(bool(x) for x in F)))
        ex={v:U(move[j] for j in bits(v)) for v in set(F)}
        X=np.array([ex[v] for v in F],dtype=object)[cube]
        for a in range(3):X=np.bitwise_and.reduceat(X.take(ordr,axis=a),offsets,axis=a)
        G=[x&y for x,y in zip(F,X[tri].tolist())]
        if G==F:return len(T),h
        F=G

out=Counter(); ex={}; tested=0
for S in sorted(reps,key=lambda S:(-U(S).bit_count(),S)):
    if monotonic()-start>252:break
    z,h=game(S); tested+=1
    outcome="abstract evasion" if h[-1][1]==len(C) else "excluded"
    out[U(S).bit_count(),outcome]+=1
    if outcome not in ex:ex[outcome]=(S,z,h)
print("tested",tested,"of",len(reps),"by labels and outcome",sorted(out.items()),
      "examples (masks,traces,(states,nonempty) by round)",ex,
      "seconds",round(monotonic()-start,2),flush=True)
```
