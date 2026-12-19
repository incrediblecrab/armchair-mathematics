```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Glucose4

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def adj(rows):
    a=list(rows)
    for j,z in enumerate(rows):
        for i in bits(z): a[i]|=1<<j
    return a

def path6(a):
    def go(v,P,ban):
        if len(P)==6: return P
        for w in bits(a[v]&~ban):
            found=go(w,P+(w,),ban|a[v]|(1<<w))
            if found: return found
    for v in range(len(a)):
        found=go(v,(v,),1<<v)
        if found: return found

def seeds():
    seen=set()
    for diag in range(4):
        sq=(0,1,2+(diag&1),5+(diag&2))
        for distinct in (False,True):
            for e in range(64 if distinct else 4):
                if distinct:
                    H=sq+(1,18,20+((e&1)<<5),24+((e&6)<<4),
                          40+((e&8)<<1)+((e&48)<<2))
                else: H=sq+(1,18,20+((e&1)<<5),56+((e&2)<<5))
                a=adj(H); n=len(a)
                perm=list(range(n))
                if distinct: perm[7],perm[8]=8,7
                else: perm[1],perm[3],perm[5],perm[7]=3,1,7,5
                alt=tuple(sum(1<<i for i in range(j) if a[perm[j]]>>perm[i]&1) for j in range(n))
                key=min(H,alt)
                if key in seen: continue
                seen.add(key)
                if not path6(a):
                    R=[(tuple(j for j in range(4) if j!=min(i,3)),4+i) for i in range(n-4)]
                    yield diag,H,R

# Coordinate patterns of an induced P6 with either one or two distinguished
# exterior vertices. Each possible labelled order is included.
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

def assign(a,I):
    return sum(1<<b for b,(i,j) in enumerate(combinations(I,2)) if a[i]>>j&1)

def groups(cols,U,I):
    q=[U]
    for i in I:
        q=[z&~cols[i] for z in q]+[z&cols[i] for z in q]
    return q

def make(H):
    n=len(H); a=adj(H); U=(1<<(1<<n))-1
    cols=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    legal=cols[0]|cols[1]|cols[2]|cols[3]
    for I in combinations(range(n),5):
        F=F5.get(assign(a,I))
        if F:
            q=groups(cols,legal,I)
            for x, in F: legal &= ~q[x]
    T=list(bits(legal)); t=len(T); E=(1<<t)-1
    cols=[sum(1<<j for j,s in enumerate(T) if s>>i&1) for i in range(n)]
    pair=[{},{}]
    for I in combinations(range(n),4):
        F=F4.get(assign(a,I))
        if F:
            q=groups(cols,E,I)
            for x,y,b in F:
                u,v=q[x],q[y]
                if u and v: pair[b][u]=pair[b].get(u,0)|v
    bad=[]
    for D in pair:
        B=[0]*t
        for u,v in D.items():
            for i in bits(u): B[i]|=v
        assert all(not (row>>i&1) for i,row in enumerate(B))
        bad.append(B)
    h=[v|(1<<i) for i,v in enumerate(a)]
    N=[v|(z<<n) for v,z in zip(h,cols)]+[v|((E^z)<<n) for v,z in zip(T,bad[1])]
    C=list(combinations_with_replacement(range(n),3)); ix={c:i for i,c in enumerate(C)}
    step=[list(bits(z)) for z in h]
    moves=[sorted({ix[tuple(sorted(d))] for d in product(step[i],step[j],step[k])}) for i,j,k in C]
    return a,T,N,C,ix,moves,bad

def fixed(N,C,moves):
    full=(1<<len(N))-1
    W=[full&~(N[i]|N[j]|N[k]) for i,j,k in C]
    while True:
        dom={}
        for z in set(W):
            u=0
            for r in bits(z):
                u|=N[r]
                if u==full: break
            dom[z]=u
        D=[dom[z] for z in W]; new=[]
        for z,M in zip(W,moves):
            for d in M:
                z &= D[d]
                if not z: break
            new.append(z)
        if new==W: return W
        W=new

def test(H,R,clock):
    n=len(H); a,T,N,C,ix,M,bad=make(H)
    W=fixed(N,C,M)
    if any(not (W[ix[c]]>>r&1) for c,r in R): return "local",0,0
    # E_s: at least one exterior vertex of type s exists. The W variables
    # need only describe a postfixed point, not the greatest fixed point.
    with Glucose4() as S:
        nv=len(T)
        def var():
            nonlocal nv
            nv+=1
            return nv
        V=[{r:var() for r in bits(z)} for z in W]
        for c,r in R: S.add_clause([V[ix[c]][r]])
        for i in range(len(T)):
            for j in bits((bad[0][i]&bad[1][i])>> (i+1)):
                S.add_clause([-(i+1),-(i+2+j)])
        for c,m in enumerate(V):
            for r,x in m.items():
                if r>=n: S.add_clause([-x,r-n+1])
        # Sources with the same target triple and same possible replies
        # share a single disjunction variable.
        for d in range(len(C)):
            aux={}
            for c in M[d]:  # cop reachability is symmetric
                for r,src in V[c].items():
                    z=W[d]&N[r]
                    if c==d or (r in V[d] and V[d][r]==src): continue
                    assert z
                    if z not in aux:
                        opt=[V[d][v] for v in bits(z)]
                        if len(opt)==1: aux[z]=opt[0]
                        else:
                            g=var(); S.add_clause([-g]+opt); aux[z]=g
                    S.add_clause([-src,aux[z]])
        S.set_phases([-i-1 for i in range(len(T))])
        S.conf_budget(30000)
        ans=S.solve_limited()
        if ans is False: return "pair-unsat",0,0
        if ans is None: return "sat-budget",0,0
        # In a real completion one arbitrary representative of each present
        # type MUST form a P6-free graph. Its edges need not realize all
        # robber transitions between types; we deliberately do not require it.
        edgevar={}; cuts=0
        while monotonic()<clock and cuts<1800:
            model={i for i in S.get_model() if i>0}
            sel=[i for i in range(len(T)) if i+1 in model]
            B=list(a)+[T[i] for i in sel]
            for j,i in enumerate(sel,n):
                for v in bits(T[i]): B[v]|=1<<j
            for j,k in combinations(range(len(sel)),2):
                i,l=sel[j],sel[k]
                if bad[0][i]>>l&1: val=True
                elif bad[1][i]>>l&1: val=False
                else: val=edgevar.get((i,l)) in model
                if val: B[n+j]|=1<<(n+k); B[n+k]|=1<<(n+j)
            P=path6(B)
            if not P: return "joint-feasible",cuts,len(sel)
            outside=sorted(sel[v-n] for v in P if v>=n)
            clause=[-(i+1) for i in outside]
            for i,l in combinations(outside,2):
                if (bad[0][i]|bad[1][i])>>l&1: continue
                if (i,l) not in edgevar: edgevar[i,l]=var()
                x=edgevar[i,l]
                clause.append(-x if x in model else x)
            S.add_clause(clause); cuts+=1
            S.conf_budget(30000); ans=S.solve_limited()
            if ans is False: return "joint-unsat",cuts,0
            if ans is None: return "sat-budget",cuts,0
        return "cut-budget",cuts,0

roots=list(seeds()); assert len(roots)==154
# Interleave the diagonal patterns so the time cap cannot mask a whole shore case.
roots.sort(key=lambda t:(len(t[1]),t[1][4:],t[0]))
counts=Counter(); cuts=Counter(); examples={}; end=monotonic()+240
for i,(dg,H,R) in enumerate(roots):
    if monotonic()>end: break
    s,k,m=test(H,R,min(end,monotonic()+2))
    counts[dg,len(H),s]+=1; cuts[s]+=k
    examples.setdefault(s,(H,k,m))
print("root counts by (diagonals, order, status)",sorted(counts.items()))
print("not tested",len(roots)-sum(counts.values()),"representative P6 cuts",dict(cuts))
print("first example per status (rows, cuts, number of selected exterior types)",examples)
```
