```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195, Glucose4
from hashlib import sha256

# The certified 211 reduction leaves the all-occupied case. Give every
# occupied slot an explicit owner. Instead of guessing all edge colours,
# branch on the recipients of the two earliest nontrivial column slots.
#
# Scan columns from left to right. A row is seen after its first hit F.
# In each column S is the greatest previously seen hit, if one exists.
# A hit strictly below S kills its row if it is not already dead: K.
# A previously dead hit D must be column-minimum, by the AP6 obstruction.
# At 90 edges the four slot bounds 24+23+22+21 are tight and no hit
# carries two tags. Hence, after omitting red cells, rows read F S* K D*
# (F S* if no K slot); columns read D K* S F*, omitting ineligible slots.
# Each vertex owns a KNOWN number of slots. Its residual blue degree counts
# only tags owned by the opposite endpoint, avoiding a large degree sum.
V=tuple(range(1,26))
E=list(combinations(V,2))
Q5=list(combinations(V,5))
start=monotonic()

def get_templates():
    maps=[[sum((1<<q[i]) for i in range(4) if (m>>i)&1) for m in range(16)]
          for q in permutations(range(4))]
    heavy=[i for i in range(1,16) if i.bit_count()>1]
    result=[]
    for sz in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
        sing=tuple(1<<j for j in range(4) for _ in range(sz[j]))
        orb=set()
        for h in combinations_with_replacement(heavy,21-len(sing)):
            if all(sum(bool(m&(1<<i)) for m in h)==7-sz[i] for i in range(4)):
                orb.add(min(tuple(sorted(a[x] for x in sing+h)) for a in maps))
        result.extend(sorted(orb))
    return result

P=IDPool()
F=P.id()
C=[[-F]]
def OR(xs):
    xs=tuple(dict.fromkeys(x for x in xs if x!=F))
    if not xs:return F
    if -F in xs:return -F
    if len(xs)==1:return xs[0]
    z=P.id()
    C.append([-z,*xs]);C.extend([[z,-x] for x in xs])
    return z
def AND(xs):return -OR([-x for x in xs])
def am(xs,k):
    if k<0:C.append([]);return
    if len(xs)>k:C.extend(CardEnc.atmost(xs,bound=k,vpool=P).clauses)
def exact(xs,k):
    am(xs,k);am([-x for x in xs],len(xs)-k)
def one(xs):
    C.append(xs);am(xs,1)

B={ij:P.id() for ij in E}
tags={}
for i,j in E:
    # Necessary geometric conditions for each tag. D requires a previous
    # killing witness i<c<d<e<j; K requires a seen hit c>i in this column.
    allow={'F':True,'S':j>=i+2,'K':j>=i+3,'D':j>=i+4}
    ls=[]
    for h in 'FSKD':
        x=P.id() if allow[h] else F
        tags[i,j,h]=x
        if x!=F:ls.append(x)
    C.append([-B[i,j],*ls])
    C.extend([[-x,B[i,j]] for x in ls])
    for x,y in combinations(ls,2):C.append([-x,-y])

def line(ijs,alphabet,required):
    seen=[F]*4
    for i,j in ijs:
        xs=[tags[i,j,h] for h in alphabet]
        for k,x in enumerate(xs):
            if x!=F:
                for z in seen[k+1:]:
                    if z!=F:C.append([-x,-z])
                if alphabet[k] in required and seen[k]!=F:C.append([-x,-seen[k]])
        seen=[OR([z,x]) for z,x in zip(seen,xs)]
    for k,h in enumerate(alphabet):
        if h in required:C.append([seen[k]])

for i in V:
    line([(i,j) for j in range(i+1,26)],'FSKD',
         set(('F' if i<=24 else '')+('K' if i<=22 else '')))
for j in V:
    line([(i,j) for i in range(1,j)],'DKSF',
         set(('S' if j>=3 else '')+('D' if j>=5 else '')))

# Independent definition-level AP test in the CNF: for middle cell (b,e),
# the two thresholds represent U_b>e and S_e>b exactly.
def sweep(A,col,rev):
    H={}
    for v in V:
        seq=[(i,v) for i in range(1,v)] if col else [(v,j) for j in range(v+1,26)]
        z=F
        for ij in (reversed(seq) if rev else seq):
            H[ij],z=z,OR([z,A[ij]])
    return H
L=sweep(B,True,False)
R=sweep(B,False,False)
U=sweep({ij:AND([b,L[ij]]) for ij,b in B.items()},False,True)
S=sweep({ij:AND([b,R[ij]]) for ij,b in B.items()},True,True)
for ij,b in B.items():C.append([-b,-U[ij],-S[ij]])

# Use threshold outputs for the residual degree, with five shared excess
# units. With all slots occupied the sum of residual degrees is exactly 90.
extras={}
for v in V:
    own=int(v<=24)+int(v<=22)+int(v>=3)+int(v>=5)
    xs=[OR([tags[v,j,'S'],tags[v,j,'D']]) for j in range(v+1,26)]
    xs+=[OR([tags[i,v,'F'],tags[i,v,'K']]) for i in range(1,v)]
    xs=[x for x in xs if x!=F]
    k=7-own
    prev=[-F]+[F]*(k+6)
    for x in xs:
        prev=[-F]+[OR([prev[j],AND([x,prev[j-1]])]) for j in range(1,len(prev))]
    C.extend([[prev[k]],[-prev[-1]]])
    extras[v]=prev[k+1:-1]
am([x for vs in extras.values() for x in vs],5)
degree_end=len(C)

# A template root has blue degree exactly seven. Channel its zero excess;
# for each pair of roots, their common red neighbourhood is triangle-free
# and every vertex there has red degree <=5 (else its six red neighbours
# are a blue clique). These clauses are valid without fixing root positions.
def attach(seq):
    M=Counter(seq+(16,17,18,19))
    Y={(i,t):P.id() for i in V for t in M}
    for i in V:one([Y[i,t] for t in M])
    for t,k in M.items():exact([Y[i,t] for i in V],k)
    bit={(i,h):OR([Y[i,t] for t in M if t<16 and t>>h&1]) for i in V for h in range(4)}
    for i in V:
        for h in range(4):C.append([-Y[i,16+h],-extras[i][0]])
    for (i,j),b in B.items():
        for h in range(4):
            for u,v in [(i,j),(j,i)]:
                y=Y[u,16+h];z=bit[v,h]
                C.extend([[-y,-z,b],[-y,z,-b]])
            C.append([-Y[i,1<<h],-Y[j,1<<h],b])
    for a,d in combinations(range(4),2):
        member={i:OR([Y[i,t] for t in M if
                      (t>=16 and t not in (16+a,16+d)) or
                      (t<16 and not (t&((1<<a)|(1<<d))))]) for i in V}
        for i,j,k in combinations(V,3):
            C.append([-member[i],-member[j],-member[k],B[i,j],B[i,k],B[j,k]])
        for i in V:
            X=[AND([member[j],-B[tuple(sorted((i,j)))]]) for j in V if i!=j]
            l=len(C);am(X,5)
            for c in C[l:]:c.append(-member[i])

def audit(M):
    pos=set(M)
    red={ij for ij,b in B.items() if b not in pos}
    mask=sum(1<<k for k,ij in enumerate(E) if ij in red)
    deg=[sum(v in ij for ij in red) for v in V]
    K=sum(all(ij in red for ij in combinations(q,2)) for q in Q5)
    A=sum(not red.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
          for a,b,c,d,e,f in combinations(V,6))
    assert len(red)==210 and max(deg)==17 and A==0
    print('MODEL red mask',hex(mask),'red K5',K,'blue AP6',A,'red degrees',dict(Counter(deg)),flush=True)
    if K==0:raise SystemExit

# Only six possible column-6 (D,S) recipient pairs before any pruning:
# i_D <= 2, i_S <=4, i_D<i_S. Enumerate rather than assume feasibility.
cubes={(d,s):[tags[d,6,'D'],tags[s,6,'S']] for d in range(1,3) for s in range(d+1,5)}
print('full-board named slot branches',list(cubes),'vars',P.top,'clauses',len(C),flush=True)

def cert(units,limit):
    form=C+[[u] for u in units]
    with Glucose4(bootstrap_with=form,with_proof=True) as sol:
        sol.conf_budget(limit)
        r=sol.solve_limited()
        if r is not False:return None
        raw=sol.get_proof() or []
    digest=sha256();cnt=0
    with Glucose4(bootstrap_with=form) as ck:
        for line in raw:
            if line.startswith('d'):continue
            ls=list(map(int,line.split()));assert ls.pop()==0
            assert not ck.propagate(assumptions=[-x for x in ls])[0]
            ck.add_clause(ls);cnt+=1;digest.update((line+'\n').encode())
        assert not ck.propagate()[0]
    return cnt,digest.hexdigest()

T=get_templates()
for label in ['degree control',3,4,7,8,9,11,14,15]:
    del C[degree_end:]
    if label!='degree control':
        attach(T[label])
        C.extend([[B[ij] for ij in combinations(q,2)] for q in Q5])
    since=monotonic();statuses={}
    with Cadical195(bootstrap_with=C) as sol:
        for key,z in cubes.items():
            sol.conf_budget(18000 if label=='degree control' else 12000)
            res=sol.solve_limited(assumptions=z)
            statuses[key]=res
            if res:audit(sol.get_model())
            if res is False:print('210',label,key,'independent RUP',cert(z,22000),flush=True)
            if monotonic()-since>24 or monotonic()-start>269:break
    print('210',label,'column 6 (D,S) statuses',statuses,'elapsed',round(monotonic()-start,1),flush=True)
    if monotonic()-start>269:break
```
