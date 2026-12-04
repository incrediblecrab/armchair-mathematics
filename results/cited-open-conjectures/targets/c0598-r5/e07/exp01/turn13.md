```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Remaining four-contact case: a dominating K4 with a unique WINNING
# position at each of its four triple openings (not unique private vertices).
# Couple the named games: every realized outside type must be compatible
# with the SAME winning states and the SAME support of outside types.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(G,m):
    return tuple(v|(((m>>i)&1)<<len(G)) for i,v in enumerate(G))+(m,)

p5=list(combinations(range(5),2))
pat={}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    c=sum((e in E)<<j for j,e in enumerate(p5))
    pat.setdefault(c,set()).add(sum(((i,5) in E)<<i for i in range(5)))

@lru_cache(None)
def coord(n):
    f=(1<<(1<<n))-1
    return tuple((f//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

@lru_cache(None)
def bad(n,s,c):
    B=0
    for m in pat[c]:
        a=(1<<(1<<n))-1
        for j,i in enumerate(s):
            a &= coord(n)[i] if m>>j&1 else ~coord(n)[i]
        B|=a
    return B

@lru_cache(None)
def projections(n):
    out=[]
    for t in combinations(range(n-1),4):
        s=t+(n-1,)
        out.append((s,tuple((s[i],1<<s[j],1<<k) for k,(i,j) in enumerate(p5))))
    return out

@lru_cache(maxsize=4000)
def ext(G):
    n=len(G)
    if n==4: return (1<<16)-2
    lo=(1<<(n-1))-1
    B=ext(tuple(v&lo for v in G[:-1]))
    B |= B<<(1<<(n-1))
    for s,pr in projections(n):
        c=sum(w for i,b,w in pr if G[i]&b)
        if c in pat: B &= ~bad(n,s,c)
    return B

O=tuple(tuple(j for j in range(4) if j!=i) for i in range(4))
G=(14,13,11,7)
for i in range(4):
    G=add(G,(1<<i)|(((1<<i)-1)<<4))
assert len(G)==8
def arena(H):
    n=len(H)
    A=ext(H)
    named=(1<<n)-1
    world=named|(A<<n)
    R=[0]*(n+(1<<n))
    for i in range(n):
        R[i]=H[i]|(1<<i)|((A&coord(n)[i])<<n)
    compatible={}
    for m in bits(A):
        z=ext(add(H,m))
        upper=z>>(1<<n)
        compatible[m]=A&(z|upper)
        R[n+m]=m|(1<<(n+m))|((A&upper)<<n)
    C=list(combinations_with_replacement(range(n),3))
    ix={c:i for i,c in enumerate(C)}
    cn=[tuple(bits(v|(1<<i))) for i,v in enumerate(H)]
    moves=[tuple({ix[tuple(sorted(d))] for d in product(*(cn[j] for j in c))}) for c in C]
    init=[world&~(R[x]|R[y]|R[z]) for x,y,z in C]
    for i,c in enumerate(O): init[ix[c]] &= 1<<(4+i)
    return n,A,R,C,ix,moves,init,compatible

def game(ar,init=None):
    n,A,R,C,ix,moves,T,co=ar
    T=T[:] if init is None else init[:]
    @lru_cache(maxsize=2400)
    def reach(B):
        z=0
        for j in bits(B): z|=R[j]
        return z
    for depth in range(1000):
        if 0 in T: return None,(depth,C[T.index(0)])
        N=[reach(v) for v in T]
        U=[]
        for i,v in enumerate(T):
            for d in moves[i]:
                v &= N[d]
                if not v: break
            U.append(v)
        if T==U: return T,depth
        T=U
    raise AssertionError

ar=arena(G)
n,A,R,C,ix,moves,init,co=ar
T,depth=game(ar)
assert T is not None
D=ix[(0,1,6)]
qroot=list(bits((R[4]&T[D])>>8))
print("root fixed states",sum(v.bit_count() for v in T),"depth",depth,
      "forced response types at (0,1,6)",qroot,flush=True)

# Edge variables are NOT made unique per type. W(C,t) means some winning
# robber of type t exists; E(t) means the type occurs at all.
nv=0
def var():
    global nv
    nv+=1
    return nv
E={m:var() for m in bits(A)}
W=[{t:var() for t in bits(B)} for B in T]
cnf=[]
for m in E:
    for v in E:
        if v<m and not co[m]>>v&1: cnf.append([-E[m],-E[v]])
for i,w in enumerate(W):
    cnf.append(list(w.values()))
    for t,x in w.items():
        if t>=8: cnf.append([-x,E[t-8]])
link={}
for i,w in enumerate(W):
    for d in moves[i]:
        if i==d: continue
        for t,x in w.items():
            key=(d,t)
            if key not in link:
                succ=[W[d][j] for j in bits(R[t]&T[d])]
                assert succ
                if len(succ)==1: link[key]=succ[0]
                else:
                    y=var()
                    cnf.append([-y]+succ)
                    link[key]=y
            cnf.append([-x,link[key]])
print("shared support SAT variables",nv,"clauses",len(cnf),
      "incompatible type pairs",sum(1 for u in E for v in E if u<v and not co[u]>>v&1),
      flush=True)

alltypes=(1<<256)-1
def lift(B,m):
    U=B>>8
    return (B&255)|(((U>>m)&1)<<8)|((U|(U<<256))<<9)
def project(B,m):
    U=B>>9
    return (B&255)|(((((U|(U>>256))&alltypes)|(((B>>8)&1)<<m)))<<8)

# Permuting matched pairs (q_i,r_i) acts on the entire game. Inspect one
# representative per S4 orbit of new types and transport ALL consequences.
perms=list(permutations(range(4)))
def image(m,p):
    return sum(1<<(p[j%4]+4*(j//4)) for j in bits(m))
maps=[[image(m,p) for m in range(256)] for p in perms]
cmaps=[[ix[tuple(sorted(p[j%4]+4*(j//4) for j in c))] for c in C] for p in perms]
tmaps=[[p[j%4]+4*(j//4) for j in range(8)]+[8+x for x in mp]
       for p,mp in zip(perms,maps)]
reps=sorted({min(mp[m] for mp in maps) for m in E},
            key=lambda m:(not any(mp[m] in qroot for mp in maps),m))
print("outside types",len(E),"S4 orbits",len(reps),flush=True)

def get_caps(S,ass=()):
    if not S.solve(assumptions=list(ass)): return None
    caps=[]
    for w in W:
        b=0
        for t,x in w.items():
            if S.solve(assumptions=list(ass)+[x]): b|=1<<t
        caps.append(b)
    return caps

start=monotonic()
stats=Counter()
stored={}
with Solver(name='g4',bootstrap_with=cnf) as S:
    assert S.solve()
    def process(m,child,cap,include_implications=True):
        _,A1,R1,C1,ix1,_,init1,_=child
        old=[ix1[c] for c in C]
        first=init1[:]
        for j,k in enumerate(old): first[k] &= lift(cap[j],m)
        U,why=game(child,first)
        transformations={}
        for g,mp in enumerate(maps):
            transformations.setdefault(mp[m],g)
        if U is None:
            for v in transformations: S.add_clause([-E[v]])
            stats['orbit excluded']+=1
            return ('impossible',why)
        killed=[]
        never=[]
        for j,k in enumerate(old):
            lost=T[j]&~project(U[k],m)
            killed.extend((j,t) for t in bits(lost))
            # If a type wins at this particular opening, name THAT vertex,
            # not a different member of the same type.
            if T[j]>>(8+m)&1 and not (U[k]>>8&1): never.append(j)
        for v,g in transformations.items():
            if include_implications:
                for j,t in killed:
                    S.add_clause([-E[v],-W[cmaps[g][j]][tmaps[g][t]]])
            for j in never:
                S.add_clause([-W[cmaps[g][j]][8+v]])
        stats['conditional cuts']+=len(killed)*len(transformations)
        stats['winning-type cuts']+=len(never)*len(transformations)
        return ('possible',len(killed),len(never))
    for m in reps:
        child=arena(add(G,m))
        stored[m]=child
        ans=process(m,child,T)
        if not S.solve():
            print("UNSAT after orbit",m,"result",ans,"stats",dict(stats),flush=True)
            break
    else:
        print("all singleton upper bounds coupled; SAT",dict(stats),flush=True)
        for roundno in range(1,5):
            if monotonic()-start>252: break
            before=dict(stats)
            changed=False
            for m in reps:
                if monotonic()-start>264: break
                if not S.solve(assumptions=[E[m]]): continue
                # Conditional support (and not merely root feasibility).
                # Any W that SAT disallows when m exists is unavailable in
                # the child game whenever this type is named.
                cap=get_caps(S,(E[m],))
                ans=process(m,stored[m],cap)
                if ans[0]=='impossible': changed=True
                if not S.solve(): break
            sat=S.solve()
            qlive=[m for m in qroot if sat and S.solve(assumptions=[W[D][8+m]])]
            possible=[m for m in E if sat and S.solve(assumptions=[E[m]])]
            print("consistency pass",roundno,"SAT",sat,"admitted types",len(possible),
                  "surviving forced replies",qlive,"elapsed",round(monotonic()-start,1),
                  flush=True)
            if not sat or monotonic()-start>252: break
            cap=get_caps(S)
            print("  jointly possible parent states",sum(b.bit_count() for b in cap),flush=True)
            signature=(tuple(cap),tuple(possible),tuple(qlive))
            if roundno>1 and signature==prev and not changed: break
            prev=signature
    final=S.solve()
    print("final shared-support test",("SAT; not a graph certificate" if final else "UNSAT"),
          "orbits inspected",len(stored),"/",len(reps),flush=True)
```
