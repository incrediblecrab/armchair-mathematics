```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def adjacency(H):
    A=list(H)
    for j,z in enumerate(H):
        for i in bits(z): A[i]|=1<<j
    return A

def paths6(A,first):
    def walk(v,p,ban):
        if len(p)==6:
            yield p
        else:
            for w in bits(A[v]&~ban):
                yield from walk(w,p+(w,),ban|A[v]|(1<<w))
    yield from walk(first,(first,),1<<first)

def seeds():
    seen=set()
    for d in range(4):
        sq=(0,1,2+(d&1),5+(d&2))
        for n in (8,9):
            for e in range(4 if n==8 else 64):
                H=sq+((1,18,20+((e&1)<<5),56+((e&2)<<5)) if n==8 else
                      (1,18,20+((e&1)<<5),24+((e&6)<<4),40+((e&8)<<1)+((e&48)<<2)))
                A=adjacency(H); p=list(range(n))
                if n==8: p[1],p[3],p[5],p[7]=3,1,7,5
                else: p[7],p[8]=8,7
                alt=tuple(sum(1<<i for i in range(j) if A[p[j]]>>p[i]&1) for j in range(n))
                key=min(H,alt)
                if key in seen: continue
                seen.add(key)
                if not any(next(paths6(A,i),None) for i in range(n)):
                    yield d,H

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
        a=self.a=adjacency(H); n=self.n=len(H)
        raw=(1<<(1<<n))-1
        col=[raw//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
        def patterns(I,U,col):
            q=[U]
            for i in I: q=[z&~col[i] for z in q]+[z&col[i] for z in q]
            return q
        def sig(I):
            return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if a[i]>>j&1)
        legal=col[0]|col[1]|col[2]|col[3]
        for I in combinations(range(n),5):
            f=F5.get(sig(I))
            if f:
                q=patterns(I,legal,col)
                for x, in f: legal&=~q[x]
        T=self.T=list(bits(legal)); E=(1<<len(T))-1
        col=[sum(1<<j for j,s in enumerate(T) if s>>i&1) for i in range(n)]
        F=[{},{}]
        for I in combinations(range(n),4):
            f=F4.get(sig(I))
            if f:
                q=patterns(I,E,col)
                for x,y,b in f:
                    if b or both:
                        u,v=q[x],q[y]
                        if u and v: F[b][u]=F[b].get(u,0)|v
        self.bad=[]
        for D in F:
            B=[0]*len(T)
            for u,v in D.items():
                for j in bits(u): B[j]|=v
            self.bad.append(B)
        h=[v|(1<<i) for i,v in enumerate(a)]
        self.N=[v|(z<<n) for v,z in zip(h,col)]+[v|((E^z)<<n) for v,z in zip(T,self.bad[1])]
        self.C=list(combinations_with_replacement(range(n),3))
        ix=self.ix={c:j for j,c in enumerate(self.C)}
        step=[list(bits(z)) for z in h]
        self.M=[sorted({ix[tuple(sorted(d))] for d in product(step[i],step[j],step[k])})
                for i,j,k in self.C]
        U=(1<<len(self.N))-1
        W=[U&~(self.N[i]|self.N[j]|self.N[k]) for i,j,k in self.C]
        while True:
            dom={0:0}
            for z in set(W):
                u=0
                for r in bits(z):
                    u|=self.N[r]
                    if u==U: break
                dom[z]=u
            D=[dom[z] for z in W]; nextW=[]
            for z,M in zip(W,self.M):
                for d in M:
                    z &= D[d]
                    if not z: break
                nextW.append(z)
            if nextW==W: break
            W=nextW
        self.W=W

def experiment(H,end):
    n=len(H); low=(1<<n)-1
    B=Arena(H,True)
    R=[(OM[min(i,3)],4+i) for i in range(n-4)]
    if any(not B.W[B.ix[c]]>>r&1 for c,r in R): return "local",0,0,0
    ti={s:i for i,s in enumerate(B.T)}; T=len(ti)
    with Glucose4() as S:
        nv=T
        def var():
            nonlocal nv
            nv+=1
            return nv
        V=[{r:var() for r in bits(z)} for z in B.W]
        for c,r in R: S.add_clause([V[B.ix[c]][r]])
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

        promoted=set(); cutset=set(); repedge={}; rounds=0
        def promote(i):
            # Conditional on an exterior representative existing, make it
            # available to all three cops, including on their first move.
            s=B.T[i]; A=Arena(H+(s,)); guard=i+1
            origin=list(range(n))+[n+i]+[n+ti[m&low] for m in A.T]
            if any(not A.W[A.ix[c]]>>r&1 for c,r in R):
                S.add_clause([-guard]); return
            for c in OM:
                b=B.ix[c]; a=A.ix[c]
                projected={origin[r] for r in bits(A.W[a])}
                for r,x in V[b].items():
                    if r not in projected: S.add_clause([-guard,-x])
                if n+i in V[b] and not A.W[a]>>n&1:
                    # Choose *a winning representative* for this single state.
                    S.add_clause([-V[b][n+i]])
            sources=[(c,r,guard) for c,r in R]
            for c in OM:
                x=V[B.ix[c]].get(n+i)
                if x and A.W[A.ix[c]]>>n&1: sources.append((c,n,x))
            for c,r,condition in sources:
                choices=set()
                for d in A.M[A.ix[c]]:
                    orig=B.ix.get(A.C[d])
                    z=A.W[d]&A.N[r]
                    if orig is None:
                        if z&low: continue
                        clause=frozenset(origin[v]-n+1 for v in bits(z))
                    else:
                        clause=frozenset(V[orig][origin[v]] for v in bits(z)
                                         if origin[v] in V[orig])
                    if condition not in clause: choices.add(clause)
                kept=[]
                for opt in sorted(choices,key=lambda z:(len(z),tuple(sorted(z)))):
                    if any(k<=opt for k in kept): continue
                    S.add_clause([-condition,*opt]); kept.append(opt)
                    if len(kept)==30: break

        def separate(sel,model):
            # One jointly P6-free choice of representatives is necessary.
            # Do not require these arbitrarily chosen representatives to
            # realize the edges used in the robber strategy.
            L=list(B.a)+[B.T[i] for i in sel]
            for j,i in enumerate(sel,n):
                for v in bits(B.T[i]): L[v]|=1<<j
            for j,k in combinations(range(len(sel)),2):
                i,l=sel[j],sel[k]
                yes=B.bad[0][i]>>l&1 or repedge.get((i,l)) in model
                if yes: L[n+j]|=1<<(n+k); L[n+k]|=1<<(n+j)
            count=0; starts=list(range(len(L)))
            offset=(rounds*7)%len(L)
            for v in starts[offset:]+starts[:offset]:
                taken=0
                for p in paths6(L,v):
                    outside=sorted(sel[u-n] for u in p if u>=n)
                    clause=[-(i+1) for i in outside]
                    for i,l in combinations(outside,2):
                        if (B.bad[0][i]|B.bad[1][i])>>l&1: continue
                        edge=(i,l)
                        if edge not in repedge: repedge[edge]=var()
                        x=repedge[edge]; clause.append(-x if x in model else x)
                    key=tuple(clause)
                    if key not in cutset:
                        cutset.add(key); S.add_clause(clause); count+=1; taken+=1
                        if taken>=12 or count>=400: break
                if count>=400: break
            return count

        while monotonic()<end:
            S.conf_budget(18000)
            res=S.solve_limited()
            if res is False: return "unsat",len(promoted),len(cutset),rounds
            if res is None: return "conflict-cap",len(promoted),len(cutset),rounds
            model={i for i in S.get_model() if i>0}
            sel=[i for i in range(T) if i+1 in model]
            rounds+=1
            add=separate(sel,model)
            fresh=[i for i in sel if i not in promoted]
            fresh.sort(key=lambda i:(-sum(V[B.ix[c]].get(n+i) in model for c in OM),i))
            for i in fresh[:4]:
                promote(i); promoted.add(i)
            if not add and not fresh:
                return "relaxation-feasible",len(promoted),len(cutset),rounds
        return "time-cap",len(promoted),len(cutset),rounds

roots=sorted(seeds(),key=lambda z:(len(z[1]),z[1][4:],z[0]))
assert len(roots)==154
end=monotonic()+245
counts=Counter(); details=[]; work=Counter()
for d,H in roots:
    if monotonic()>=end: break
    s,p,k,r=experiment(H,min(end,monotonic()+(12 if len(H)==8 else 3)))
    counts[d,len(H),s]+=1; work["promoted"]+=p; work["P6 cuts"]+=k; work["models"]+=r
    if len(H)==8 or s=="unsat": details.append((H,s,p,k,r))
print("root results (diagonals, order, status)",sorted(counts.items()))
print("not tested",len(roots)-sum(counts.values()),"work",dict(work))
print("order-eight and all SAT exclusions (rows,status,promotions,cuts,models)",details)
```
