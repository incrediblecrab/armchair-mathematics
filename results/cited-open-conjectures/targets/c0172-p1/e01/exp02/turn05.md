```python
from itertools import product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter, deque
from time import monotonic

clock = monotonic()
C, I = range(4), range(5)
W = list(product(C, repeat=5))
def shift(w,t): return w[t:]+w[:t]
def proper(p): return all(p[i]!=p[i-1] for i in I)
def perm(p):
    a=list(dict.fromkeys(p))
    a += [c for c in C if c not in a]
    return tuple(a.index(c) for c in C)
per = {w:perm(w) for w in W}
norm = {w:tuple(per[w][c] for c in w) for w in W}
Q = [w for w in W if proper(w)]
P = sorted({norm[w] for w in Q})
K = [k for k in product(range(5),repeat=5) if sum(k)==5 and k==min(shift(k,t) for t in I)]
def bits(cs): return reduce(or_,(1<<c for c in cs),0)
def sat(m): return 15 if m.bit_count()>=3 else m
mp = {d:[bits(d[c] for c in C if m>>c&1) for m in range(16)] for d in set(per.values())}
F = (15,)*5
@lru_cache(None)
def spin(x,t):
    p,m=x; w=shift(p,t)
    return norm[w],tuple(mp[per[w]][b] for b in shift(m,t))

def geom(k):
    J=[]; fs=[]; a=0
    for j,n in enumerate(k):
        J.append(tuple((a+t)%5 for t in range(n+1)))
        for _ in range(n):
            fs.append((a,(a+1)%5,5+j)); a=(a+1)%5
        fs.append((a,5+j,5+(j+1)%5))
    return J,[[j for j in I if i in J[j]] for i in I],fs
def local(p,q,J,H,fs):
    w=p+q
    bad=sum(1<<j for j,(a,b,c) in enumerate(fs) if w[a]==w[b] or w[b]==w[c] or w[c]==w[a])
    add=tuple(bits(q[j] for j in ns) for ns in H)
    seen=tuple(sat((1<<q[j-1])|(1<<q[(j+1)%5])|bits(p[i] for i in J[j])) for j in I)
    return bad,add,seen

cap={(p,tuple(sat(bits((h,p[i-1],p[(i+1)%5]))) for i in I))
     for p in P for h in set(C)-set(p)}
U=set(cap)|{(p,F) for p in P}
arcs=[]
for k in K:
    js,hs,fs=geom(k); layer=[]
    for p in P:
        for q in Q:
            bad,add,z=local(p,q,js,hs,fs)
            y=(norm[q],tuple(mp[per[q]][m] for m in z))
            layer.append((p,bad,add,y))
            if bad==0: U.update(spin(y,t) for t in I)
    arcs.append(layer)

U=sorted(U,key=lambda x:(-sum(m.bit_count() for m in x[1]),x))
N=len(U); ix={x:i for i,x in enumerate(U)}
G={p:[(i,m) for i,(w,m) in enumerate(U) if w==p] for p in P}
def fails(m,add):
    return sum(1<<v for v in I if (m[v]|add[v]).bit_count()<3)
down=[sum(1<<i for i,b in G[p] if all((a&c)==a for a,c in zip(b,m))) for p,m in U]
rot=[[ix[spin(x,t)] for t in I] for x in U]
ALL=(1<<1024)-1
face=[sum(1<<m for m in range(1024) if m>>f&1) for f in range(10)]
allow=[ALL^reduce(or_,(face[f] for f in range(10) if b>>f&1),0) for b in range(1024)]
tables=[]; ends=[]
for k,layer in zip(K,arcs):
    js,hs,fs=geom(k)
    inc=[reduce(or_,(face[f] for f,tri in enumerate(fs) if v in tri),0) for v in range(10)]
    needs=[[reduce(and_,(inc[offset+i] for i in I if b>>i&1),ALL)
            for b in range(32)] for offset in (0,5)]
    old={}; new={}
    def incoming(p,add):
        key=(p,add)
        if key not in old: old[key]=[(i,needs[0][fails(m,add)]) for i,m in G[p]]
        return old[key]
    tab=[[0]*N for x in U]
    for p,bad,add,(q,z) in layer:
        key=(q,z)
        if key not in new:
            new[key]=[(j,needs[1][sum(1<<v for v in I if (m[v]&z[v])!=m[v])])
                      for j,m in G[q]]
        for i,v in incoming(p,add):
            allowed=v&allow[bad]
            if allowed:
                row=tab[i]
                for j,b in new[key]: row[j] |= allowed&b
    pool={}
    tables.append([[pool.setdefault(x,x) for x in row] for row in tab])

    # Exact acceptance of a LAST belt: q has no outside neighbors and need
    # not be proper. A rainbow marked triangle saturates all three corners
    # by putting the missing color on its new degree-three vertex.
    end=[0]*N
    for p in P:
        for q in W:
            bad,add,z=local(p,q,js,hs,fs)
            v=allow[bad]&needs[1][sum(1<<i for i in I if z[i]!=15)]
            if v:
                for i,b in incoming(p,add): end[i] |= v&b
            if all(end[i]==ALL for i,_ in G[p]): break
    ends.append(end)
print("compiled",len(K),"shapes,",N,"promise states in",round(monotonic()-clock,1),"s",flush=True)

@lru_cache(None)
def maxima(s):
    out=[]
    while s:
        i=(s&-s).bit_length()-1; out.append(i); s &= ~down[i]
    return tuple(out)
@lru_cache(None)
def orbit(s):
    return frozenset(reduce(or_,(down[rot[i][t]] for i in maxima(s)),0) for t in I)
@lru_cache(None)
def common(s,ki):
    tab=tables[ki]
    return sum(1<<j for j,col in enumerate(zip(*(tab[i] for i in maxima(s))))
               if reduce(or_,col,0)==ALL)
def covers(s,b): return s&b==b
S=reduce(or_,(down[ix[x]] for x in cap),0)
basis=set(orbit(S)); queue=deque([(S,0)])
while queue:
    s,depth=queue.popleft()
    if s not in basis: continue
    for u in sorted(orbit(s)):
        for ki in range(len(K)):
            v=common(u,ki)
            if any(covers(v,b) for b in basis): continue
            o=orbit(v)
            basis={b for b in basis if not any(covers(b,a) for a in o)}
            basis.update(o); queue.append((v,depth+1))

# Recheck the finished invariant directly, without relying on what was
# visited, pruned, or removed in the construction of the antichain.
assert any(covers(S,b) for b in basis)
assert all(orbit(b)<=basis for b in basis)
assert all(any(covers(common(b,ki),c) for c in basis) for b in basis for ki in range(len(K)))
def terminal(p):
    A=set(C)-{p[i] for i in (0,2,3,4)}
    B=set(C)-{p[i] for i in (0,1,2)}
    return any(a!=b for a in A for b in B)
def hits(b):
    return len({U[i][0] for i in maxima(b) if terminal(U[i][0])})
assert min(map(hits,basis))>0
print("invariant ideals",len(basis),"rotation orbits",len({orbit(b) for b in basis}),
      "closure checks",len(K)*len(basis),"terminal-hit histogram in fixed orientation",
      sorted(Counter(map(hits,basis)).items()),flush=True)
special=(1,0,0,2,2)
ski=K.index(min(shift(special,t) for t in I))
for label,indices in (("OOOIIOIIOI",[ski]),("all last collars",range(len(K)))):
    hist=Counter()
    for b in basis:
        for ki in indices:
            v=reduce(or_,(ends[ki][i] for i in maxima(b)),0)
            hist[v.bit_count()]+=1
    print(label,"#accepted final masks -> #invariant/shape checks:",sorted(hist.items()),flush=True)
print("finished in",round(monotonic()-clock,1),"s")
```
