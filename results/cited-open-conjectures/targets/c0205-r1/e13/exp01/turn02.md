```python
from itertools import combinations
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Independently refute a=1 with a static relaxation: all 12 heavy
# arcs must have separators, but full strong connectivity is not imposed.
X, Y, V = tuple(range(7)), tuple(range(7,15)), tuple(range(15))
I = {(0,7),(0,8),(1,9),(2,10)}
H = [(u,v) for u in Y for v in X]
pool, F = IDPool(), []
var = pool.id
A = {(u,v):var() for u in V for v in V if u != v
     and (u not in X or v not in Y or (u,v) in I)}
def add(*c):
    F.append(list(c))
def card(lits,bound,how="equals",gate=0):
    for c in getattr(CardEnc,how)(lits=list(lits),bound=bound,vpool=pool).clauses:
        F.append(([-gate] if gate else []) + c)
for e in sorted(I):
    add(A[e])
exc = [var() for _ in X]
card(exc,1)
for u in V:
    card([b for (i,j),b in A.items() if i==u],3 if u in X else 4)
    col = [b for (i,j),b in A.items() if j==u]
    if u in X:
        card(col+[-exc[u]],5)
    else:
        card(col,3)

# Exact necessary boundary constraints for nonempty subsets of one class.
for P in (X,Y):
    for m in range(1,1<<len(P)):
        U = [p for i,p in enumerate(P) if m>>i&1]
        outside = sorted(set(P)-set(U))
        fixed = ({v for u,v in I if u in U} if P==X else
                 {u for u,v in I if v in U})
        if len(fixed)<3:
            for T in combinations(outside,min(len(outside),2-len(fixed))):
                add(*(A[i,j] if P==X else A[j,i] for i in U
                      for j in outside if j not in T))

def partition(on=0):
    L,S,R = [[var() for i in V] for _ in range(3)]
    for p in zip(L,S,R):
        add(*([-on] if on else []),*p)
        for i,j in combinations(p,2):
            add(-i,-j)
        if on:
            for i in p:
                add(-i,on)
    card(S,2,"atmost")
    return L,S,R

def mixed(L,S,R,m=0):
    pre = [-m] if m else []
    # In a mixed cut a=2 needs four distinct tails. At a=0 the
    # only exit from L intersect X is through at most two interface tails.
    # Deleting those tails forces L intersect X to consist of them alone.
    # The single-interface tail then cannot have two internal X successors.
    # At a=1, deleting x0 and the unique S intersect X likewise proves
    # that L intersect X is {x0}. Its unique internal successor is in S.
    add(*pre,L[0])
    for i in X[1:]:
        add(*pre,-L[i])
        add(*pre,-A[0,i],S[i])
    for i in (9,10):
        add(*pre,R[i])
    for i in (7,8):
        add(*pre,-R[i])
    add(*pre,*(S[i] for i in Y))

PL,PS,PR=partition()
mixed(PL,PS,PR)
plant={e:var() for e in H}
card(plant.values(),1)
for (u,v),b in A.items():
    if (u,v) not in plant:
        add(-PL[u],-PR[v],-b)
    else:
        t=plant[u,v]
        add(-PL[u],-PR[v],-b,t)
        for w in (PL[u],PR[v],b):
            add(-t,w)

# Lex leaders use a single common vector. All listed permutations
# preserve the fixed interface, with no restriction on the degree-5 label.
def lex_ge(pairs):
    pre=0
    used=set()
    for x,y in pairs:
        if x==y or (y,x) in used:
            continue
        used.add((x,y))
        cond=[-pre] if pre else []
        add(*cond,x,-y)
        z=var()
        add(*cond,-x,-y,z)
        add(*cond,x,y,z)
        pre=z

perms=[[(i,j)] for G in (X[3:],Y[4:],(7,8)) for i,j in combinations(G,2)]
perms.append([(1,2),(9,10)])
for swaps in perms:
    p=list(V)
    for i,j in swaps:
        p[i],p[j]=p[j],p[i]
    pairs=[(row[i],row[p[i]]) for row in (PL,PS) for i in V]
    for table in (plant,{e:A[e] for e in H},A):
        pairs.extend((b,table[p[i],p[j]]) for (i,j),b in table.items())
    lex_ge(pairs)

witness={}
for u,v in H:
    on=A[u,v]
    L,S,R=partition(on)
    add(-on,L[u])
    add(-on,R[v])
    for (i,j),b in A.items():
        if (i,j)!=(u,v):
            add(-L[i],-R[j],-b)
    pureL,pureR,M=var(),var(),var()
    add(-on,pureL,pureR,M)
    for i in X:
        add(-pureL,-L[i])
    for i in Y:
        add(-pureR,-R[i])
    mixed(L,S,R,M)
    for (i,j),(ll,rr) in witness.items():
        if u==i:
            for t in V:
                add(-R[t],-rr[t])
        if v==j:
            for t in V:
                add(-L[t],-ll[t])
    witness[u,v]=L,R

digest=lambda lines: sha256("".join(lines).encode()).hexdigest()
print("a=1 static necessary CNF",pool.top,len(F),
      digest(" ".join(map(str,c))+" 0\n" for c in F),flush=True)
start=monotonic()
with Glucose4(bootstrap_with=F,with_proof=True) as g:
    ans=None
    while ans is None and monotonic()-start<165:
        g.conf_budget(3000)
        ans=g.solve_limited()
    print("SAT result",ans,"conflicts",g.accum_stats()["conflicts"],
          "seconds",round(monotonic()-start,2),flush=True)
    proof=(g.get_proof() or []) if ans is False else []
if ans is False:
    n=0
    with Minisat22(bootstrap_with=F) as ck:
        for line in proof:
            if line.startswith("d"):
                continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-x for x in c])
            assert not ok,("not RUP",n,c)
            ck.add_clause(c)
            n+=1
        assert not ck.propagate()[0]
    print("RUP verified",n,"additions; proof SHA-256",
          digest(line+"\n" for line in proof),flush=True)
```
