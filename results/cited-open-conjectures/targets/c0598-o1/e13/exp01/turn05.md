```python
from itertools import combinations, combinations_with_replacement, permutations, product, islice
from collections import Counter
from functools import lru_cache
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

def p6(A):
    def go(v,P,ban):
        if len(P)==6:
            if P[0]<P[-1]: yield P
        else:
            for w in bits(A[v]&~ban):
                yield from go(w,P+(w,),ban|A[v]|(1<<w))
    for v in range(len(A)): yield from go(v,(v,),1<<v)

def templates(k):
    F={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def edge(i,j): return abs(p.index(i)-p.index(j))==1
        g=sum(1<<b for b,(i,j) in enumerate(combinations(range(k),2)) if edge(i,j))
        t=tuple(sum(1<<i for i in range(k) if edge(i,j)) for j in range(k,6))
        if k==4: t+=(int(edge(4,5)),)
        F.setdefault(g,set()).add(t)
    return F
F5,F4=templates(5),templates(4)
OM=[tuple(j for j in range(4) if j!=i) for i in range(4)]

class Arena:
    def __init__(self,H,both=False):
        a=self.a=adj(H); n=self.n=len(H)
        raw=(1<<(1<<n))-1
        col=[raw//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
        def pat(I,U,col):
            q=[U]
            for i in I: q=[z&~col[i] for z in q]+[z&col[i] for z in q]
            return q
        def sig(I):
            return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if a[i]>>j&1)
        legal=col[0]|col[1]|col[2]|col[3]
        for I in combinations(range(n),5):
            f=F5.get(sig(I))
            if f:
                q=pat(I,legal,col)
                for x, in f: legal&=~q[x]
        T=self.T=list(bits(legal)); E=(1<<len(T))-1
        col=[sum(1<<j for j,s in enumerate(T) if s>>i&1) for i in range(n)]
        D=[{},{}]
        for I in combinations(range(n),4):
            f=F4.get(sig(I))
            if f:
                q=pat(I,E,col)
                for x,y,b in f:
                    if b or both:
                        u,v=q[x],q[y]
                        if u and v: D[b][u]=D[b].get(u,0)|v
        self.bad=[]
        for d in D:
            z=[0]*len(T)
            for u,v in d.items():
                for j in bits(u): z[j]|=v
            self.bad.append(z)
        h=[v|(1<<i) for i,v in enumerate(a)]
        self.N=[v|(z<<n) for v,z in zip(h,col)]+[v|((E^z)<<n) for v,z in zip(T,self.bad[1])]
        self.full=(1<<len(self.N))-1
        self.C=list(combinations_with_replacement(range(n),3))
        ix=self.ix={c:j for j,c in enumerate(self.C)}
        step=[list(bits(z)) for z in h]
        self.M=[sorted({ix[tuple(sorted(d))] for d in product(step[i],step[j],step[k])})
                for i,j,k in self.C]
        safe=[self.full&~(self.N[i]|self.N[j]|self.N[k]) for i,j,k in self.C]
        self.W=self.iterate(safe)[-1]

    def iterate(self,W):
        hist=[W]
        while True:
            dom={0:0}
            for z in set(W):
                u=0
                for r in bits(z):
                    u|=self.N[r]
                    if u==self.full: break
                dom[z]=u
            D=[dom[z] for z in W]; new=[]
            for z,M in zip(W,self.M):
                for d in M:
                    z &= D[d]
                    if not z: break
                new.append(z)
            if new==W: return hist
            hist.append(new); W=new

def run(H,end):
    n=len(H); low=(1<<n)-1
    B=Arena(H,True); T=len(B.T); ti={s:i for i,s in enumerate(B.T)}
    req=[(B.ix[OM[i]],4+i) for i in range(4)]
    if any(not B.W[c]>>v&1 for c,v in req): return "local",{}
    stats=Counter()
    with Glucose4() as S, Glucose4() as J:
        nv=T
        def var():
            nonlocal nv
            nv+=1
            return nv
        V=[{r:var() for r in bits(z)} for z in B.W]
        for c,r in req: S.add_clause([V[c][r]])
        for i in range(T):
            for j in bits((B.bad[0][i]&B.bad[1][i]) & ~((1<<(i+1))-1)):
                S.add_clause([-(i+1),-(j+1)])
        for m in V:
            for r,x in m.items():
                if r>=n: S.add_clause([-x,r-n+1])
        for d in range(len(V)):
            aux={}
            for c in B.M[d]:
                if d==c: continue
                for r,x in V[c].items():
                    z=B.W[d]&B.N[r]
                    if z not in aux:
                        opt=[V[d][v] for v in bits(z)]
                        assert opt
                        if len(opt)==1: aux[z]=opt[0]
                        else:
                            g=var(); S.add_clause([-g]+opt); aux[z]=g
                    S.add_clause([-x,aux[z]])
        S.set_phases([-i for i in range(1,T+1)])

        # Independent oracle: if *no* representatives of a selected palette
        # can coexist, learn a palette core, not a cut on a particular model.
        edgevars={}; jcuts=set()
        def joint(sel,limit):
            U=[i+1 for i in sel]
            for rnd in range(200):
                if monotonic()>limit: return None
                J.conf_budget(3000)
                ok=J.solve_limited(assumptions=U)
                if ok is None: return None
                if not ok:
                    core=J.get_core()
                    assert core and all(x in U for x in core)
                    S.add_clause([-x for x in core])
                    stats["palette cores"]+=1
                    return False
                model={i for i in J.get_model() if i>0}
                A=list(B.a)+[B.T[i] for i in sel]
                for j,i in enumerate(sel,n):
                    for v in bits(B.T[i]): A[v]|=1<<j
                for j,k in combinations(range(len(sel)),2):
                    i,l=sel[j],sel[k]
                    if B.bad[0][i]>>l&1 or edgevars.get((i,l)) in model:
                        A[n+j]|=1<<(n+k); A[n+k]|=1<<(n+j)
                count=0
                for P in islice(p6(A),180):
                    outside=sorted(sel[v-n] for v in P if v>=n)
                    clause=[-(i+1) for i in outside]
                    for i,l in combinations(outside,2):
                        if (B.bad[0][i]|B.bad[1][i])>>l&1: continue
                        x=edgevars.setdefault((i,l),T+len(edgevars)+1)
                        clause.append(-x if x in model else x)
                    key=tuple(clause)
                    if key not in jcuts:
                        J.add_clause(clause); jcuts.add(key); count+=1
                if not count:
                    assert next(p6(A),None) is None
                    return True
                stats["representative cuts"]+=count
            return None

        @lru_cache(None)
        def promoted(i):
            A=Arena(H+(B.T[i],))
            origin=list(range(n))+[n+i]+[n+ti[m&low] for m in A.T]
            pre=[0]*len(B.N)
            for v,u in enumerate(origin): pre[u]|=1<<v
            base=[A.ix[c] for c in B.C]
            back={d:c for c,d in enumerate(base)}
            return A,origin,pre,base,back

        def probe(i,selset,model,active):
            A,origin,pre,base,back=promoted(i)
            stats["conditioned games"]+=1
            available=low
            for j in selset: available|=pre[n+j]
            init=[w&available for w in A.W]
            cache={}
            for c,d in enumerate(base):
                z=active[c]
                if z not in cache:
                    w=0
                    for r in bits(z): w|=pre[r]
                    cache[z]=w
                init[d]&=cache[z]
            hist=A.iterate(init); last=hist[-1]
            # A cause is a disjunction of positive, currently false parent
            # literals. If none changes, the state stays losing. Descending
            # loss ranks justify every recursively generated explanation.
            @lru_cache(None)
            def explain(d,v):
                bit=1<<v
                if not A.W[d]&bit: return 0
                u=origin[v]
                if not init[d]&bit:
                    if u>=n and u-n not in selset: return 1<<(u-n+1)
                    x=V[back[d]].get(u)
                    assert x not in model
                    return (1<<x) if x else 0
                rank=next(k for k,W in enumerate(hist) if not W[d]&bit)
                prev=hist[rank-1]; N=A.N[v]
                opts=(h for h in A.M[d] if not N&prev[h])
                h=min(opts,key=lambda j:(A.W[j]&N).bit_count())
                reason=0
                for r in bits(A.W[h]&N): reason|=explain(h,r)
                return reason

            cuts=set()
            def learn(conditions,d,positions):
                why=0
                for v in bits(positions): why|=explain(d,v)
                pos=tuple(bits(why))
                assert all(x not in model for x in pos)
                cuts.add(tuple(sorted(-x for x in conditions))+pos)
            for c,r in req:
                d=base[c]
                if not last[d]>>r&1: learn((i+1,),d,1<<r)
            # If a type wins an old state, choose the marked vertex to be
            # the winning representative. Otherwise a winning robber can be
            # any vertex of its projected type, including an unmarked copy.
            for c,d in enumerate(base):
                x=V[c].get(n+i)
                if x in model and not last[d]>>n&1: learn((x,),d,1<<n)
            if not cuts:
                for c,d in enumerate(base):
                    for u in bits(active[c]):
                        if not last[d]&pre[u]:
                            learn((i+1,V[c][u]),d,A.W[d]&pre[u])
                    if len(cuts)>=24: break
            for clause in sorted(cuts,key=lambda q:(len(q),q))[:24]:
                S.add_clause(clause); stats["game clauses"]+=1
            return bool(cuts)

        while monotonic()<end:
            S.conf_budget(18000)
            sat=S.solve_limited()
            if sat is False: return "excluded",dict(stats)
            if sat is None: return "conflict-cap",dict(stats)
            model={i for i in S.get_model() if i>0}
            sel=[i for i in range(T) if i+1 in model]; selset=set(sel)
            active=[sum(1<<r for r,x in m.items() if x in model) for m in V]
            stats["master models"]+=1
            hit=0
            order=sorted(sel,key=lambda i:(-sum(bool(active[c]>>(n+i)&1) for c,r in req),i))
            for i in order:
                if monotonic()>=end: return "time-cap",dict(stats)
                hit+=probe(i,selset,model,active)
                if hit>=3: break
            if hit and stats["master models"]%5: continue
            j=joint(sel,min(end,monotonic()+1.0))
            if j is True and not hit:
                stats["selected exterior types"]=len(sel)
                return "conditioned-relaxation-feasible",dict(stats)
            if j is None and not hit and monotonic()<end:
                j=joint(sel,min(end,monotonic()+4.0))
                if j is True:
                    stats["selected exterior types"]=len(sel)
                    return "conditioned-relaxation-feasible",dict(stats)
                if j is None: return "representative-cap",dict(stats)
        return "time-cap",dict(stats)

# Finish the difficult equal-reply case first, including its private K4.
deadline=monotonic()+245
total=Counter()
for a,b in [(52,120),(52,56),(20,56)]:
    for dg in (0,1,2,3):
        H=(0,1,2+(dg&1),5+(dg&2),1,18,a,b)
        assert next(p6(adj(H)),None) is None
        status,stats=run(H,min(deadline,monotonic()+19.5))
        total[status]+=1
        print("rows",H,status,stats,flush=True)
print("equal-reply root totals",dict(total))
```
