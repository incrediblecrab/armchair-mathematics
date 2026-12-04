```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import time

G=nx.Graph()
for i in range(3):
    j=(i+1)%3
    G.add_edges_from([(i,j),(i+3,j+3),(i,i+3)])
    G.add_edges_from((6+i,v) for v in (i,j,i+3,j+3))
E=sorted(tuple(sorted(e)) for e in G.edges())
ei={e:i for i,e in enumerate(E)}
def edge(u,v): return ei[tuple(sorted((u,v)))]
cycles=[]
def dfs(P):
    u=P[-1]
    if len(P)>=3 and G.has_edge(P[0],u) and P[1]<u:
        cycles.append(tuple(P))
    for v in G[u]:
        if v>P[0] and v not in P: dfs(P+[v])
for u in range(9): dfs([u])
cuts=[tuple(((m>>u)^(m>>v))&1 for u,v in E) for m in range(256)]
ineq=[]
for C in cycles:
    if G.subgraph(C).number_of_edges()!=len(C): continue
    es=[edge(u,v) for u,v in zip(C,C[1:]+C[:1])]
    for f in range(1,len(C)+1,2):
        for P in combinations(es,f):
            N=tuple(i for i in es if i not in P)
            cd=tuple(sum(d[i] for i in P)-sum(d[i] for i in N) for d in cuts)
            ineq.append((P,N,(f-1)//2,cd))
autos=[tuple(edge(h[u],h[v]) for u,v in E)
       for h in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
seen=set(); faces=[]
for C in sorted(c for c in cycles if len(c)==9):
    es=[edge(u,v) for u,v in zip(C,C[1:]+C[:1])]
    for f in (7,5):
        for P in combinations(es,f):
            N=tuple(i for i in es if i not in P)
            key=tuple(sorted(P)),tuple(sorted(N))
            if key in seen: continue
            orbit={(tuple(sorted(h[i] for i in P)),tuple(sorted(h[i] for i in N))) for h in autos}
            seen.update(orbit)
            faces.append((C,es,P,len(orbit)))

@lru_cache(None)
def truth(b):
    n=1<<b
    return (1<<n)-1,tuple((((1<<(1<<i))-1)<<(1<<i))*(((1<<n)-1)//((1<<(2<<i))-1)) for i in range(b))

# Integral (9:4) certificate search, with exact independent recheck.
pals=[m for m in range(512) if m.bit_count()==4]
full=(1<<len(pals))-1
allowed={(q,m):sum(1<<i for i,n in enumerate(pals)
                   if 4-q<=(m&n).bit_count()<=5-q) for m in pals for q in range(1,6)}
def color(q):
    def rec(remaining,D,X):
        if not remaining: return X
        u=min(remaining,key=lambda u:D[u].bit_count())
        choices=D[u]; rem=remaining-{u}
        while choices:
            bit=choices&-choices; choices-=bit
            m=pals[bit.bit_length()-1]
            T=D[:]
            for v in G[u]:
                if v in rem: T[v]&=allowed[q[edge(u,v)],m]
            if all(T[v] for v in rem):
                Y=rec(rem,T,{**X,u:m})
                if Y is not None: return Y
        return None
    X=rec(set(range(9)),[1]+[full]*8,{})
    if X is None: return None
    t=[4-(X[u]&X[v]).bit_count() for u,v in E]
    assert all(ti<=qi<=ti+1 for ti,qi in zip(t,q))
    return t

def testface(C,es,P):
    # If the two cycle arcs have lengths 2d and ell-2d,
    # pairing a chord with each arc gives d-s <= q <= d,
    # s=(ell-11)/2. Here s is zero or one.
    lens=[1 if i in P else 2 for i in es]
    ell=sum(lens); s=(ell-11)//2
    pos={C[i]:sum(lens[:i]) for i in range(9)}
    lo=[]; hi=[]
    for u,v in E:
        a=abs(pos[u]-pos[v])
        d=(ell-a if a%2 else a)//2
        lo.append(max(1,d-s)); hi.append(min(5,d))
    assert all(lo[i]==hi[i]==(5 if i in P else 1) for i in es)
    var=[i for i in range(21) if lo[i]!=hi[i]]
    assert all(hi[i]==lo[i]+1 for i in var)
    vi={i:j for j,i in enumerate(var)}
    one,bits=truth(len(var))
    @lru_cache(None)
    def le(J,t):
        if t<0: return 0
        if t>=len(J): return one
        x=J[-1]; b=bits[abs(x)-1]
        if x<0: b^=one
        return (b&le(J[:-1],t-1))|((one^b)&le(J[:-1],t))
    eligible=one; rows=[]
    for plus,minus,h,cd in ineq:
        # lhs = base + sum of positive or complemented bit literals.
        J=tuple(sorted([vi[i]+1 for i in plus if i in vi]+[-vi[i]-1 for i in minus if i in vi]))
        base=sum(lo[i] for i in plus)-sum(lo[i] for i in minus)-sum(i in vi for i in minus)
        eligible &= le(J,11*h-base)
        rows.append((J,9*h-base,cd))
    todo=eligible
    for m,d in enumerate(cuts):
        if not todo: break
        if not all(d[i] for i in P): continue
        take=todo
        for i in range(21):
            if hi[i]==5 and not d[i]:
                if lo[i]==5: take=0; break
                take&=one^bits[vi[i]]
        if not take: continue
        for J,b,cd in rows:
            take &= le(J,b+cd[m])
            if not take: break
        todo^=take
    irr=todo.bit_count(); palettes=0; fail=None
    while todo:
        a=(todo&-todo).bit_length()-1
        q=[lo[i]+((a>>vi[i])&1) if i in vi else lo[i] for i in range(21)]
        t=color(q)
        if t is None:
            fail=''.join(map(str,q)); break
        palettes+=1; take=todo
        for i in var:
            if not t[i]<=lo[i]<=t[i]+1: take &= bits[vi[i]]
            if not t[i]<=hi[i]<=t[i]+1: take &= one^bits[vi[i]]
        assert (take>>a)&1
        todo^=take
    le.cache_clear()
    return len(var),eligible.bit_count(),irr,palettes,fail

start=time.monotonic(); stats=Counter(); maxima=Counter()
for C,es,P,orb in faces:
    nvar,n,irr,palsused,fail=testface(C,es,P)
    f=len(P)
    for k,v in [('orbits',1),('labeled_faces',orb),('labeled_profile_face_pairs',n*orb),
                ('irreducible_pairs',irr*orb),('irreducible_on_representatives',irr),
                ('explicit_palettes_on_representatives',palsused)]:
        stats[f,k]+=v
    maxima[f,'variables']=max(maxima[f,'variables'],nvar)
    maxima[f,'eligible_per_face']=max(maxima[f,'eligible_per_face'],n)
    maxima[f,'irreducible_per_face']=max(maxima[f,'irreducible_per_face'],irr)
    if fail:
        print("unscaled failure (needs unrestricted LP):",fail,C,P,flush=True)
        break
    if sum(stats[f,'orbits'] for f in (5,7))%400==0:
        print("orbits finished",sum(stats[f,'orbits'] for f in (5,7)),flush=True)
print("exhaustive signed Hamiltonian face results:",sorted(stats.items()))
print("maxima:",sorted(maxima.items()),"seconds",round(time.monotonic()-start,1))
```
