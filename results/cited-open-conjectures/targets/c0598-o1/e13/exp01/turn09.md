```python
from itertools import combinations, combinations_with_replacement, permutations, product, islice
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def adj(H):
    A=list(H)
    for j,z in enumerate(H):
        for i in bits(z): A[i]|=1<<j
    return A

def paths(A,k,offset=0):
    def go(v,P,ban):
        if len(P)==k:
            if P[0]<P[-1]: yield P
        else:
            for w in bits(A[v]&~ban):
                yield from go(w,P+(w,),ban|A[v]|(1<<w))
    for j in range(len(A)):
        v=(j+offset)%len(A)
        yield from go(v,(v,),1<<v)

def templates(k):
    F={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def edge(i,j): return abs(p.index(i)-p.index(j))==1
        s=sum(1<<b for b,(i,j) in enumerate(combinations(range(k),2)) if edge(i,j))
        t=tuple(sum(1<<i for i in range(k) if edge(i,j)) for j in range(k,6))
        if k==4: t+=(int(edge(4,5)),)
        F.setdefault(s,set()).add(t)
    return F
F5,F4=templates(5),templates(4)
OM=[tuple(j for j in range(4) if j!=i) for i in range(4)]

def arena(H):
    n=len(H); A=adj(H); U=(1<<(1<<n))-1
    cols=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    def groups(I,z,cols):
        q=[z]
        for i in I: q=[g&~cols[i] for g in q]+[g&cols[i] for g in q]
        return q
    def sig(I):
        return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if A[i]>>j&1)
    legal=cols[0]|cols[1]|cols[2]|cols[3]
    for I in combinations(range(n),5):
        f=F5.get(sig(I))
        if f:
            q=groups(I,legal,cols)
            for x, in f: legal&=~q[x]
    T=list(bits(legal)); E=(1<<len(T))-1
    cols=[sum(1<<j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
    bans={}
    for I in combinations(range(n),4):
        f=F4.get(sig(I))
        if f:
            q=groups(I,E,cols)
            for x,y,b in f:
                if b and q[x] and q[y]: bans[q[x]]=bans.get(q[x],0)|q[y]
    bad=[0]*len(T)
    for u,v in bans.items():
        for j in bits(u): bad[j]|=v
    h=[v|(1<<i) for i,v in enumerate(A)]
    N=[v|(z<<n) for v,z in zip(h,cols)]+[v|((E^z)<<n) for v,z in zip(T,bad)]
    C=list(combinations_with_replacement(range(n),3)); ix={c:i for i,c in enumerate(C)}
    step=[list(bits(z)) for z in h]
    M=[sorted({ix[tuple(sorted(e))] for e in product(step[i],step[j],step[k])}) for i,j,k in C]
    U=(1<<len(N))-1
    W=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    while True:
        dom={}
        for z in set(W):
            u=0
            for r in bits(z):
                u|=N[r]
                if u==U: break
            dom[z]=u
        D=[dom[z] for z in W]; new=[]
        for z,m in zip(W,M):
            for d in m:
                z &= D[d]
                if not z: break
            new.append(z)
        if W==new: break
        W=new
    return T,N,C,ix,M,W

def test(diagonal,end):
    H=(0,1,2+(diagonal&1),5+(diagonal&2),1,18,52,120)
    n=len(H); A=adj(H)
    T,N,C,ix,M,W=arena(H); R=[(ix[c],4+i) for i,c in enumerate(OM)]
    assert all(W[c]>>v&1 for c,v in R)
    tix={s:i for i,s in enumerate(T)}
    # good[d]: types with an actual distinguished representative surviving
    # at d in its promoted arena. pair[i][d][b]: possible types of a
    # second winning representative at d, with incidence b to the first.
    good=[0]*len(C); pair={}
    for i,t in enumerate(T):
        TT,NN,CC,jx,MM,WW=arena(H+(t,))
        if any(not WW[jx[C[c]]]>>r&1 for c,r in R): continue
        first=1<<i
        proj=[1<<tix[s&255] for s in TT]
        lift={}
        arr=[]
        for c in range(len(C)):
            z=WW[jx[C[c]]]
            if z>>n&1: good[c]|=first
            z >>= n+1
            if z not in lift:
                a=b=0
                for j in bits(z):
                    if TT[j]>>n&1: b|=proj[j]
                    else: a|=proj[j]
                lift[z]=(a,b)
            arr.append(lift[z])
        pair[i]=arr

    stats=Counter()
    # Clone lemma: replace each vertex by a sufficiently large clique,
    # complete across original edges. Projection preserves evasion; an
    # induced P6 cannot use two vertices of a twin clique. Thus every
    # reply in a finite forced play tree may have its own vertex, even
    # when an existing vertex or a pass was a legal winning reply.
    with Glucose4() as S:
        nv=0
        def var():
            nonlocal nv
            nv+=1
            return nv
        dom=[]; state=[]; parent=[]; vals=[]; edges={}
        obligations=set()
        def add(d,src,types):
            j=len(dom); L=list(bits(types)); D={i:var() for i in L}
            S.add_clause(list(D.values()))
            # The eight actual root incidence variables imply at-most-one
            # among distinct masks, as well as identifying edges for P6 cuts.
            for v in range(n):
                e=var(); edges[v,n+j]=e
                for i,x in D.items(): S.add_clause([-x,e if T[i]>>v&1 else -e])
            for k,old in enumerate(vals):
                e=var(); edges[n+k,n+j]=e
                if src==n+k: S.add_clause([e])
                # Marking either endpoint must still allow the other endpoint
                # with its specified winning state and their *same* edge bit.
                for i,x in old.items():
                    for b in (0,1):
                        allowed=pair[i][d][b]
                        opt=[y for l,y in D.items() if allowed>>l&1 and pair[l][state[k]][b]>>i&1]
                        if len(opt)<len(D):
                            S.add_clause([-x,-e if b else e]+opt)
            if src<n: S.add_clause([edges[src,n+j]])
            dom.append(types); state.append(d); parent.append(src); vals.append(D)
            obligations.add((src,d)); stats["slots"]+=1

        def separate(model):
            L=list(A)+[0]*len(dom)
            for (u,v),x in edges.items():
                if x in model: L[u]|=1<<v; L[v]|=1<<u
            count=0
            for P in islice(paths(L,6,stats["models"]%len(L)),450):
                clause=[]
                for b,u in enumerate(P):
                    for h in range(b):
                        v=P[h]
                        if max(u,v)>=n:
                            e=edges[tuple(sorted((u,v)))]
                            clause.append(-e if b==h+1 else e)
                S.add_clause(clause); count+=1
            stats["path cuts"]+=count
            return L,count

        def select(L):
            opts=[]
            for c,r in R+[(state[k],n+k) for k in range(len(dom))]:
                for d in M[c]:
                    if (r,d) in obligations: continue
                    g=good[d]
                    if r<n:
                        g &= N[r]>>n
                    else:
                        k=r-n
                        p=0
                        for i in bits(dom[k]): p|=pair[i][d][1]
                        g &= p
                    if not g: return d,r,0
                    # Prefer constraints not already realized, in this
                    # model, by a marked or named winner at the target.
                    existing=any(dd==d and (v==r or L[r]>>v&1)
                                 for dd,v in R+[(state[k],n+k) for k in range(len(dom))])
                    if existing: continue
                    safe=~sum(1<<u for u in set(C[d]))
                    for u in C[d]: safe&=~L[u]
                    actual=((L[r]|1<<r)&safe).bit_count()
                    reuse=sum(g==z for z in dom)
                    opts.append(((bool(actual),g.bit_count()+3*reuse,actual,r,d),d,r,g))
            return min(opts)[1:] if opts else None

        while monotonic()<end:
            S.conf_budget(18000); ans=S.solve_limited()
            if ans is False: return "excluded",dict(stats),[(C[d],r) for d,r in zip(state,parent)]
            if ans is None: return "SAT-budget",dict(stats),None
            model={x for x in (S.get_model() or []) if x>0}
            L,cuts=separate(model); stats["models"]+=1
            if cuts: continue
            stats["jointly P6-free models"]+=1
            if len(dom)>=40: return "slot-cap",dict(stats),None
            p=select(L)
            if p is None: return "restricted-obligations-saturated",dict(stats),None
            d,r,g=p
            if not g: return "no possible promoted reply",dict(stats),(C[d],r)
            add(d,r,g)
            if len(dom) in (8,16,24,32):
                print("diagonal",diagonal,"slots",len(dom),"domain sizes",
                      [z.bit_count() for z in dom],"cuts",stats["path cuts"],flush=True)
        return "time-cap",dict(stats),None

start=monotonic()
for d,seconds in [(1,100),(0,72),(3,72)]:
    status,stats,cert=test(d,min(start+248,monotonic()+seconds))
    print("rainbow-private-K4, square diagonals",d,status,stats,"forced tree if closed",cert,flush=True)
```
