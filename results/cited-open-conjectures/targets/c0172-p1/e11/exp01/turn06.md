```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from pysat.solvers import Solver

def tri(a,b,c):
    return tuple(sorted((a,b,c)))

def edgefaces(F):
    D={}
    for f in sorted(F):
        for e in combinations(f,2):
            D.setdefault(e,[]).append(f)
    return D

def flips(F,D):
    for (a,b),fs in D.items():
        if len(fs)!=2: continue
        c,=set(fs[0])-{a,b}
        d,=set(fs[1])-{a,b}
        if tuple(sorted((c,d))) not in D:
            yield fs,(tri(a,c,d),tri(b,c,d))

def base(r):
    b=r.randrange(7,14); outer=tuple(range(b)); P=list(outer); F=set()
    while len(P)>3:
        i=r.randrange(len(P))
        F.add(tri(P[i-1],P[i],P[(i+1)%len(P)])); P.pop(i)
    F.add(tri(*P)); n=b+r.randrange(3,10)
    for v in range(b,n):
        f=r.choice(sorted(F)); F.remove(f)
        F.update(tri(a,b,v) for a,b in combinations(f,2))
    for _ in range(4*n):
        opts=list(flips(F,edgefaces(F)))
        if not opts: break
        old,new=r.choice(opts); F.difference_update(old); F.update(new)
    # Work on reduced bases: no unmarked interior degree-three vertex
    # can act as a hidden face guard in a purported star conflict.
    while True:
        inc={}
        for f in F:
            for v in f: inc.setdefault(v,[]).append(f)
        v=next((v for v in sorted(inc) if v>=b and len(inc[v])==3),None)
        if v is None: break
        fs=inc[v]; link=set.union(*map(set,fs))-{v}
        assert len(link)==3 and tuple(sorted(link)) not in F
        F.difference_update(fs); F.add(tuple(sorted(link)))
    ids={v:j for j,v in enumerate(sorted(set.union(*map(set,F))))}
    F=frozenset(tuple(ids[v] for v in f) for f in F)
    D=edgefaces(F); N=[set() for _ in ids]
    for a,b in D: N[a].add(b); N[b].add(a)
    assert len(N)-len(D)+len(F)==1
    assert {e for e,fs in D.items() if len(fs)==1}=={
        tuple(sorted((outer[i-1],outer[i]))) for i in range(len(outer))}
    assert all(len(fs)<=2 for fs in D.values())
    assert all(len(N[u])>=4 for u in range(len(outer),len(N)))
    return outer,F,N

def hall(U,W,N,O):
    d={u:min(3,len(N[u]))-min(3,len(N[u]&W)) for u in U}
    T=sorted(u for u in U if d[u])
    owner={}
    def aug(u,seen):
        for v in sorted(N[u]&U):
            if v in seen: continue
            seen.add(v)
            if v not in owner or aug(owner[v],seen):
                owner[v]=u; return True
        return False
    deficit=sum(d.values())-sum(aug(u,set()) for u in T for _ in range(d[u]))
    small=[]
    if deficit:
        for k in (2,3):
            for t in combinations(T,k):
                if not set(t)&set(O) or sum(len(N[u])>=4 for u in t)<2: continue
                def excess(s):
                    return sum(d[u] for u in s)-len(set().union(*(N[u]&U for u in s)))
                if excess(t)>0 and all(excess(s)<=0 for j in range(1,k) for s in combinations(t,j)):
                    small.append(t)
    return deficit,small

@lru_cache(None)
def words(m):
    if not m: return ((),)
    return tuple(w+(c,) for w in words(m-1) for c in range(min(3,max(w,default=-1)+1)+1))

def lit(v,c): return 4*v+c+1

def variables(V):
    C=[]
    for v in sorted(V):
        z=[lit(v,c) for c in range(4)]
        C.append(z); C.extend([-x,-y] for x,y in combinations(z,2))
    return C

def exterior(G,W,I,fixes):
    C=variables(W)
    for a,b in edgefaces(G):
        for c in range(4): C.append([-lit(a,c),-lit(b,c)])
    with Solver(name='g4',bootstrap_with=C) as s:
        return sum(1<<j for j,f in enumerate(fixes) if s.solve(assumptions=f))

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b

def show(ws,mask):
    return [''.join(map(str,ws[j])) for j in bits(mask)]

def run():
    r=Random(620847); hist=Counter(); dist=Counter()
    best=None; bestJ=None; visited=set(); stop=False
    for geom in range(550):
        O,F,N=base(r); n=len(N); V=set(range(n))
        for attempt in range(12):
            target=r.randrange(4,min(13,n))
            X={r.choice(O)}
            while len(X)<target:
                front=set.union(*(N[v] for v in X))-X
                X.add(r.choice(sorted(front)))
            G=frozenset(f for f in F if X.isdisjoint(f))
            if not G: continue
            W=set.union(*map(set,G)); U=V-W
            I=tuple(sorted(W&set.union(*(N[u] for u in U))))
            if not 3<=len(I)<=7: continue
            stamp=(F,G)
            if stamp in visited: continue
            visited.add(stamp); hist["distinct base/guard placements screened"]+=1
            d,H=hall(U,W,N,O)
            if not d: continue
            hist["failed matching"]+=1
            if not H: continue
            hist["minimal boundary-touching multi-high Hall sets of size 2 or 3 (placements)"]+=1
            ws=words(len(I)); fixes=[[lit(v,c) for v,c in zip(I,w)] for w in ws]
            C=variables(U|set(I)); S={u:4*n+u+1 for u in U}
            for u,s in S.items():
                for omit in combinations(range(4),min(3,len(N[u]))-1):
                    C.append([-s]+[lit(v,c) for v in N[u] for c in range(4) if c not in omit])
            with Solver(name='g4',bootstrap_with=C) as sol:
                on=list(S.values())
                A=sum(1<<j for j,f in enumerate(fixes) if sol.solve(assumptions=f+on))
                G0=G; fixedfaces=F-G; stack=[G]; seen={G}; depth={G:0}
                rejected={}; localmin=10**9
                def conflict(j):
                    if j not in rejected:
                        f=fixes[j]; found=None
                        for t in H:
                            # All other U-stars are on. Each star of this
                            # minimal Hall set must be essential for this word.
                            if all(sol.solve(assumptions=f+[s for v,s in S.items() if v!=u]) for u in t):
                                found=t; break
                        rejected[j]=found
                    return rejected[j]
                while stack:
                    G=stack.pop()
                    B=exterior(G,W,I,fixes)
                    assert B
                    overlap=A&B; k=overlap.bit_count(); localmin=min(localmin,k)
                    hist["exact paired supports"]+=1
                    if G!=G0: hist["guarded-exterior retriangulations"]+=1
                    if k==1: hist["singleton"]+=1
                    coupled=[(j,conflict(j)) for j in bits(B&~A) if conflict(j) is not None]
                    if coupled: hist["supports rejecting a word through an essential Hall set"]+=1
                    key=(k,-len(coupled),n,len(I))
                    if best is None or key<best[0] or (coupled and (bestJ is None or key<bestJ[0])):
                        data=dict(outer=O,unguarded_faces=tuple(sorted(fixedfaces)),
                                  guarded_faces=tuple(sorted(G)),U=sorted(U),interface=I,
                                  deficit=d,minimal_Hall=H,
                                  U_support=(A.bit_count(),len(ws)),W_support=B.bit_count(),
                                  intersection=show(ws,overlap),
                                  essential=[(''.join(map(str,ws[j])),t) for j,t in coupled])
                        if best is None or key<best[0]: best=key,data
                        if coupled and (bestJ is None or key<bestJ[0]): bestJ=key,data
                    if not k:
                        print("EMPTY; reconstruct and count independently",best,flush=True)
                        stop=True; break
                    if (k<=5 or coupled) and depth[G]<3 and len(seen)<24:
                        D=edgefaces(fixedfaces|G)
                        for old,new in flips(fixedfaces|G,D):
                            if all(f in G for f in old):
                                G1=(G-frozenset(old))|frozenset(new)
                                if G1 not in seen:
                                    seen.add(G1); stack.append(G1); depth[G1]=depth[G]+1
                                    if len(seen)>=24: break
                dist[len(I),localmin]+=1
            if stop or hist["exact paired supports"]>=3600: break
        if stop or hist["exact paired supports"]>=3600: break
    print("counts",dict(hist))
    print("placement distribution (actual interface size, smallest tested intersection)",sorted(dist.items()))
    print("strongest",best)
    print("strongest with an exposed, essential Hall set",bestJ)

run()
```
