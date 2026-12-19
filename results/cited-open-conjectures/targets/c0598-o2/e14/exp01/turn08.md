```python
from itertools import combinations as cb, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def bits(m):
    while m:
        h=m&-m; yield h.bit_length()-1; m^=h

def extend(A,t):
    n=len(A)
    return tuple(m|((t>>j&1)<<n) for j,m in enumerate(A))+(t,)

def p6(A):
    def dfs(z,ban,d):
        if d==6:return True
        return any(dfs(q,ban|A[z]|(1<<q),d+1) for q in bits(A[z]&~ban))
    return any(dfs(z,1<<z,1) for z in range(len(A)))

def scaffold(e):
    # v,x,i,r,b0,b1,j0,y0. The final three are chosen winning replies
    # to (v,x,b0), (v,i,b0), (x,i,b0), respectively.
    A=[0]*8
    for i,j in [(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),
                (3,4),(3,5),(3,6),(3,7)]+[
                    p for h,p in enumerate([(5,6),(5,7),(6,7)]) if e>>h&1]:
        A[i]|=1<<j; A[j]|=1<<i
    return tuple(A)

def cls(t):
    if not t&8:return 'O'
    if t&1:return 'Y'
    if t&2:return 'J'
    if t&4:return 'B'
    return 'U'

ss=[(b,j,y,u) for b in range(2,10) for j in range(1,10)
    for y in range(1,10) for u in range(8) if b+j+y+u<=11]
todo="""2260 2350 2440 3250 3340 4240 4330 2252 2261 2270 2342 2351 2360 2441
2450 2531 2540 3242 3251 3260 3332 3341 3350 3431 3440 3530 4241 4250 4331
4340 4421 4430 4520 5231 5240 5321 5330 5420 6230 6320""".split()
todo={tuple(map(int,t)) for t in todo}
surv={s:[] for s in ss}
st=monotonic()
for e in range(8):
    A=scaffold(e)
    if p6(A):
        print("core",e,"already induces P6");continue
    C=[a|1<<z for z,a in enumerate(A)]
    types=[t for t in range(1,256) if (cls(t)!='U' or t&48==48)
           and not p6(extend(A,t))]
    pool=IDPool()
    V={t:pool.id(('t',t)) for t in types}
    cnf=[]
    def cap(lits,k,gate=None):
        if len(lits)<=k:return
        f=CardEnc.atmost(lits,bound=k,vpool=pool).clauses if k>=0 else [[]]
        cnf.extend(c if gate is None else [-gate]+c for c in f)
    for z,a in enumerate(A):
        cap([V[t] for t in types if t>>z&1],11-a.bit_count())
    # All required traces are taken from one common set. Merging duplicates
    # here loses no replies to cops restricted to the eight named vertices.
    forced={t:[] for t in types}; badpairs=0
    for t,u in cb(types,2):
        H=extend(A,t)
        can0=not ({cls(t),cls(u)}=={'B','U'}) and not p6(extend(H,u))
        can1=not p6(extend(H,u|256))
        if not can0 and not can1:
            cnf.append([-V[t],-V[u]]); badpairs+=1
        elif not can0:
            forced[t].append(V[u]);forced[u].append(V[t])
    for t in types:
        cap(forced[t],11-t.bit_count(),V[t])
    # Persistent game on the eight named vertices; grant permanent evasion
    # when the robber steps to a selected ninth-vertex trace.
    from itertools import combinations_with_replacement as cwr
    states={}; Dlist=list(cwr(range(8),3))
    for D in Dlist:
        forbidden=C[D[0]]|C[D[1]]|C[D[2]]
        for z in bits(255&~forbidden):
            states[D,z]=pool.id(('w',D,z))
    for (D,z),w in states.items():
        dest={tuple(sorted(f)) for f in product(*(bits(C[c]) for c in D))}
        for F in dest:
            fm=sum(1<<c for c in set(F))
            replies=[states[F,q] for q in bits(C[z]) if (F,q) in states]
            replies.extend(V[t] for t in types if t>>z&1 and not t&fm)
            cnf.append([-w]+replies)
    for D,z in [((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7)]:
        cnf.append([states[D,z]])
    caps={}
    for c in "BJYU":
        T=[V[t] for t in types if cls(t)==c]
        for k in range(9):
            g=pool.id(('cap',c,k));cap(T,k,g);caps[c,k]=g
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        ct=0
        for s in ss:
            lim=[s[0]-2,s[1]-1,s[2]-1,s[3]]
            if sol.solve(assumptions=[caps[c,k] for c,k in zip("BJYU",lim)]):
                surv[s].append(e);ct+=1
    print("core",e,"types",len(types),"incompatible pairs",badpairs,"feasible signatures",ct,flush=True)
print("Of 40 formerly unresolved, now excluded:",sorted(s for s in todo if not surv[s]))
print("Survivor multiplicities among the 40:",Counter(len(surv[s]) for s in todo))
print("Counts among all 330:",Counter(len(x) for x in surv.values()),"elapsed",round(monotonic()-st,2))
```
