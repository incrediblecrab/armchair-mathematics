```python
from itertools import combinations, permutations
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

V = tuple(range(15))
def partitions(n, lo=3):
    if n == 0:
        yield ()
    for a in range(lo, n+1):
        for tail in partitions(n-a, a):
            yield (a,)+tail

# The first cycle contains v=0. Only the other cycles may be reordered.
shapes = [(r,)+p for r in range(3,13) for p in partitions(15-r)]
der = {h:[p for p in permutations(range(h)) if all(i!=j for i,j in enumerate(p))]
       for h in (2,3,4)}

def lens(s):
    unseen = (1<<15)-1
    ls = []
    while unseen:
        x = (unseen & -unseen).bit_length()-1
        n = 0
        while unseen >> x & 1:
            unseen ^= 1<<x
            n += 1
            x = s[x]
        ls.append(n)
    return tuple(sorted(ls,reverse=True))

def formula(shape):
    pool = IDPool()
    edge = {(x,y):pool.id() for x in V for y in V if x!=y}
    same = {p:pool.id() for p in combinations(V,2)}
    C = []
    def card(L,k):
        C.extend(CardEnc.atmost(L,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def eq(x,y):
        return same[min(x,y),max(x,y)]
    for (x,y),e in same.items():
        a,b = edge[x,y],edge[y,x]
        C.extend([[a,b,e],[-a,-b],[-a,-e],[-b,-e]])
    for x,y,z in combinations(V,3):
        a,b,c = eq(x,y),eq(x,z),eq(y,z)
        C.extend([[-a,-b,c],[-b,-c,a],[-c,-a,b]])
    flags=[]
    for x in V:
        E=[eq(x,y) for y in V if x!=y]
        card(E,2)
        for j in range(len(E)): C.append(E[:j]+E[j+1:])  # At least two.
        out=[edge[x,y] for y in V if x!=y]
        inc=[edge[y,x] for y in V if x!=y]
        if x==0:
            card(inc,2)
            card(out,10)
        else:
            f=pool.id()
            flags.append(f)
            for L in (out,inc): card(L+[-f],8)
    card(flags,2)
    s=[]
    for k in shape:
        a=len(s)
        s.extend([*range(a+1,a+k),a])
    assert sorted(s)==list(V)
    for x in V: C.append([edge[x,s[x]]])
    base=lens(s)
    for h in der:
        for A in combinations(V,h):
            for p in der[h]:
                Y=tuple(s[A[j]] for j in p)
                if any(x==y for x,y in zip(A,Y)): continue
                t=s.copy()
                for x,y in zip(A,Y): t[x]=y
                ls=lens(t)
                if ls[-1]>=3 and (len(ls)<len(base) or (len(ls)==len(base) and ls>base)):
                    C.append([-edge[x,y] for x,y in zip(A,Y)])
    pred=shape[0]-1
    assert s[pred]==0
    return C, [[[-edge[x,0],sign*eq(x,pred)] for x in V if x not in (0,pred)]
               for sign in (1,-1)]

def replay(C,proof):
    # Monotone DRUP replay: ignoring deletions preserves soundness.
    # This independent solver is used ONLY for Boolean unit propagation.
    n=0
    with Minisat22(bootstrap_with=C) as check:
        for line in [*proof,'0']:
            if line.startswith('d '): continue
            row=list(map(int,line.split()))
            assert row and row[-1]==0 and 0 not in row[:-1]
            clause=row[:-1]
            ok,_=check.propagate(assumptions=[-x for x in clause])
            if ok:
                raise ValueError(('failed RUP',n,clause))
            n+=1
            if not clause: return n
            check.add_clause(clause)
    raise AssertionError("no checked empty clause")

start=monotonic()
cert=[]
unfinished=[]
digest=sha256()
print("rooted shapes",len(shapes),shapes,flush=True)
for shape in shapes:
    if monotonic()-start>235:
        print("wall budget at",shape,flush=True)
        break
    C,splits=formula(shape)
    result=[]
    for name,extra in zip(('same','different'),splits):
        F=C+extra
        with Glucose4(bootstrap_with=F,with_proof=True) as S:
            S.conf_budget(35000)
            ok=S.solve_limited()
            if ok is False:
                proof=S.get_proof()
                n=replay(F,proof)
                cert.append((shape,name,n))
                digest.update(repr((shape,name)).encode()+b'\n')
                digest.update('\n'.join(proof).encode()+b'\n')
                result.append(f'UNSAT/{n} RUP')
            else:
                unfinished.append((shape,name,ok))
                result.append('SAT' if ok else 'budget')
    print(shape,*result,'elapsed',round(monotonic()-start,1),flush=True)
print('checked',len(cert),'of',2*len(shapes),'RUP additions',sum(x[2] for x in cert),
      'aggregate proof SHA256',digest.hexdigest(),'unfinished attempted',unfinished,flush=True)
```
