```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def ids(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def bm(it):
    return sum(1<<i for i in it)

def interval(h,lo,hi,budget):
    start=monotonic()
    rows=[tuple(sorted((i,(i+2)%5))) for i in range(5) for _ in range(1+(i<h))]
    rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
    d=len(rows)
    A=[bm(j for j,z in enumerate(rows) if i in z) for i in range(5)]
    T=A+[t for k in (3,2,1,0) for z in combinations(range(d),k)
         if (t:=bm(z)) not in A and (k or hi<=6)]
    m=len(T); alltypes=(1<<m)-1
    V=[]; typ=[]; group=[]
    for i,t in enumerate(T):
        a=len(V)
        V.extend(t|(bm(z)<<d) for z in combinations(range(hi),3-t.bit_count()))
        group.append(((1<<(len(V)-a))-1)<<a)
        typ.extend([i]*(len(V)-a))
    n=len(V); U=(1<<n)-1
    G=[x>>d for x in V]
    N=[bm(j for j,y in enumerate(V) if not x&y) for x in V]
    M=[a|1<<i for i,a in enumerate(N)]
    safe=[U^a for a in M]
    sub=[bm(i for i,g in enumerate(G) if g>>p==0) for p in range(hi+1)]
    pref=[bm(i for i,g in enumerate(G) if not (g>>p)&((g>>p)+1)) for p in range(hi+1)]
    idx={t:i for i,t in enumerate(T)}
    autos=set()
    for shift,sign in product(range(5),(1,-1)):
        imgs=[tuple(sorted((shift+sign*v)%5 for v in z)) for z in rows]
        keys=sorted(set(imgs))
        old=[[i for i,z in enumerate(imgs) if z==k] for k in keys]
        new=[[i for i,z in enumerate(rows) if z==k] for k in keys]
        if any(len(x)!=len(y) for x,y in zip(old,new)): continue
        for perm in product(*(permutations(x) for x in new)):
            f=dict(pair for x,y in zip(old,perm) for pair in zip(x,y))
            autos.add(tuple(idx[bm(f[j] for j in ids(v))] for v in T))
    sat=Solver(name="g4",bootstrap_with=[[i+1] for i in range(5)])
    nv=m
    def var():
        nonlocal nv
        nv+=1
        return nv
    for f in sorted(autos):
        eq=None
        for i,j in enumerate(f):
            if i<5 or i==j: continue
            pre=[] if eq is None else [-eq]
            sat.add_clause(pre+[i+1,-j-1])
            z=var()
            sat.add_clause(pre+[i+1,j+1,z]); sat.add_clause(pre+[-i-1,-j-1,z])
            eq=z
    @lru_cache(maxsize=24000)
    def proj(S):
        return bm(i for i,g in enumerate(group) if S&g)
    @lru_cache(maxsize=24000)
    def lift(B):
        S=0
        for i in ids(B): S|=group[i]
        return S
    def dil(S):
        R=S
        for i in ids(S): R|=N[i]
        return R
    def comps(S):
        while S:
            K=S&-S
            while (l:=K|(S&dil(K)))!=K: K=l
            yield K
            S^=K
    def paths(S,cap):
        def rec(v,F,P):
            B=N[v]&F
            if len(P)==5:
                for w in ids(B):
                    if P[0]<w: yield P+(w,)
            else:
                for w in ids(B): yield from rec(w,F&~N[v],P+(w,))
        z=0
        for v in ids(S):
            for P in rec(v,S^(1<<v),(v,)):
                yield P
                z+=1
                if z==cap: return
    cuts=set(); conf=[0]*m; pb={}
    def cut(P):
        key=tuple(sorted({typ[v] for v in P if typ[v]>=5}))
        if key in cuts: return
        assert all(not G[v]>>lo for v in P)
        assert len(set(P))==6 and all((not V[P[i]]&V[P[j]])==(j==i+1)
                                      for i,j in combinations(range(6),2))
        for f in autos:
            q=tuple(sorted(f[i] for i in key))
            if q in cuts: continue
            cuts.add(q); sat.add_clause([-i-1 for i in q])
            if len(q)==1: conf[q[0]]=alltypes
            if len(q)==2:
                a,b=q
                conf[a]|=1<<b; conf[b]|=1<<a
            if len(q)==3:
                for a,b in combinations(q,2):
                    c=next(i for i in q if i not in (a,b))
                    pb[a,b]=pb.get((a,b),0)|1<<c
    for k in (1,2,3):
        for pos in combinations(range(6),6-k):
            other=sorted(set(range(6))-set(pos))
            for vals in permutations(range(5),6-k):
                if vals[0]>vals[-1]: continue
                if any(bool(N[v]>>w&1)!=(j==i+1)
                       for (i,v),(j,w) in combinations(zip(pos,vals),2)): continue
                P=dict(zip(pos,vals))
                def fill(t,B):
                    if t==k:
                        cut(tuple(P[j] for j in range(6))); return
                    j=other[t]; F=B
                    for i,v in P.items(): F &= N[v] if abs(i-j)==1 else safe[v]
                    for w in ids(F):
                        P[j]=w
                        fill(t+1,B&~lift(conf[typ[w]]))
                        del P[j]
                fill(0,sub[3]&~31)
    @lru_cache(maxsize=18000)
    def ok(q):
        B=alltypes
        for i in q: B&=~conf[i]
        for a,b in combinations(q,2): B&=~pb.get((a,b),0)
        return B
    def types(H):
        return tuple(sorted({typ[i] for i in H}))
    def req(q):
        return [-i-1 for i in q if i>=5]
    stats=Counter()
    for i in range(5,m):
        x=next(ids(group[i]))
        for j in range(m):
            if i==j or conf[i]>>j&1: continue
            seen=set()
            for y in ids(group[j]&pref[G[x].bit_length()]&sub[lo]):
                k=(G[x]&G[y]).bit_count()
                if k in seen: continue
                seen.add(k)
                F=N[x]&safe[y]
                if F&31: continue
                q=tuple(sorted((i,j))); B=proj(F)&ok(q)
                if B&(1<<i|1<<j): continue
                sat.add_clause(req(q)+[r+1 for r in ids(B)])
                stats['fold']+=1

    def placements(S,k):
        def rec(H,B,g):
            if len(H)==k:
                yield H
            else:
                for v in ids(B&pref[g]):
                    yield from rec(H+(v,),B&~((1<<(v+1))-1),max(g,G[v].bit_length()))
        yield from rec((),S&sub[lo],0)

    domseen=set()
    def domcut(D):
        q=types(D); B=U
        for v in D: B &= safe[v]
        Q=proj(B)&ok(q)
        for f in autos:
            left=tuple(sorted(f[i] for i in q)); right=tuple(sorted(f[i] for i in ids(Q)))
            if (left,right) not in domseen:
                domseen.add((left,right)); sat.add_clause(req(left)+[i+1 for i in right])

    roots={}
    def root(H):
        if H in roots: return roots[H]
        W=lift(ok(types(H)))
        for v in H: W&=safe[v]
        blocks={}
        for j in range(hi):
            key=tuple(g>>j&1 for g in (G[v] for v in H))
            blocks[key]=blocks.get(key,0)|1<<j
        reps={}
        Hlabels=0
        for v in H: Hlabels|=G[v]
        for r in ids(W):
            key=(typ[r],tuple((G[r]&b).bit_count() for b in blocks.values()))
            reps.setdefault(key,r)
        Z={r:var() for r in reps.values()}
        sat.add_clause(req(types(H))+list(Z.values()))
        for r,z in Z.items(): sat.add_clause([-z,typ[r]+1])
        roots[H]=(W,Z,Hlabels)
        return roots[H]
    def getdom(K,C,k):
        opts=sorted(C,key=lambda v:((K&safe[v]).bit_count(),G[v].bit_count(),G[v]))
        for i in opts:
            if not K&safe[i]: return (i,)
            if k==2:
                B=K&safe[i]
                j=next((v for v in opts if not B&safe[v]),None)
                if j is not None: return (i,j)
    def guard(H,S,C,model):
        new=H not in roots
        W=S
        if new:
            for v in H: W&=safe[v]
            if any(getdom(K,C,3-len(H)) is None for K in comps(W)): return False
        W,Z,hlabels=root(H)
        active=bm(i for i,z in Z.items() if z>len(model) or model[z-1]>0)
        progress=new
        for K in comps(W&S):
            if not active&K: continue
            D=getdom(K,C,3-len(H))
            if D is None: continue
            F=W&lift(ok(types(H+D))); bd=proj(dil(K)&F&~K)
            B=F; labels=hlabels
            for v in D: B&=safe[v]; labels|=G[v]
            alt=proj(B)
            if not lift(alt)&S and alt.bit_count()<bd.bit_count(): bd=alt
            assert not lift(bd)&S
            tail=req(types(D))+[j+1 for j in ids(bd)]
            for r,z in Z.items():
                if K>>r&1 and (labels|G[r]).bit_count()<=lo:
                    # For EVERY intermediate pool one can realize H,r,D
                    # together. Embed that pool into the high graph fixing
                    # H,r,D. Absence of the frontier confines the robber.
                    sat.add_clause([-z,*tail])
                    if active>>r&1: progress=True
        return progress

    ans='TIME_SLICE'
    while monotonic()-start<budget:
        if not sat.solve(): ans='EXHAUSTED'; break
        model=sat.get_model()
        S=lift(bm(x-1 for x in model if 0<x<=m))
        stats['models']+=1
        ps=list(paths(S&sub[3],32))
        if ps:
            for P in ps: cut(P)
            continue
        Ks=list(comps(S))
        if len(Ks)>1:
            for K in Ks:
                if K&1: continue
                r=next(ids(K))
                sat.add_clause([-typ[r]-1]+[i+1 for i in ids(proj(dil(K)&~K))])
            continue
        nd=0
        for D in placements(S,3):
            a,b,c=D
            if not S&safe[a]&safe[b]&safe[c]:
                domcut(D); nd+=1
                if nd==10: break
        if nd: continue
        C=list(ids(S&sub[min(4,lo)]))
        done=False
        for k in (1,2):
            for H in placements(S,k):
                if guard(H,S,C,model): done=True; break
            if done: break
        if done: continue
        # A low-pool witness is usable at every size in the interval.
        for size in range(4,lo+1):
            ps=list(paths(S&sub[size],16))
            if ps:
                for P in ps: cut(P)
                done=True; break
        if not done:
            ans=('NEEDS_GAME',[T[i] for i in ids(proj(S))]); break
    print((h,lo,hi),ans,dict(stats),'path support sizes',dict(Counter(map(len,cuts))),
          'guard modules',len(roots),'domination clauses',len(domseen),
          'sec',round(monotonic()-start,2),flush=True)
    sat.delete()
    for f in (ok,proj,lift): f.cache_clear()

for h,lo,hi,t in ((2,4,6,16),(2,7,14,20),(1,4,6,38),(1,7,14,48),
                  (0,4,6,67),(0,7,14,82)):
    interval(h,lo,hi,t)
```
