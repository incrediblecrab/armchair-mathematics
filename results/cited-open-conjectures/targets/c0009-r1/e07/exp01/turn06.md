```python
from itertools import combinations, permutations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()

def solve(S, sec):
    t = Timer(max(0.1, sec), S.interrupt)
    t.daemon = True
    t.start()
    try:
        return S.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()

def verify(F, proof):
    n = 0
    sha = sha256()
    with Solver(name='m22') as Q:
        conflict = any(not Q.add_clause(c, no_return=False) for c in F)
        for line in proof:
            sha.update((line+'\n').encode())
            if line.startswith('d'): continue
            c = list(map(int, line.split()))
            assert c.pop() == 0 and 0 not in c
            if not conflict:
                assert not Q.propagate(assumptions=[-x for x in c])[0], (n,c)
                conflict = not Q.add_clause(c, no_return=False)
            n += 1
            if not c: break
        assert conflict
    return n, sha.hexdigest()

def zig(k):
    return tuple(i//2 if i%2==0 else k-1-i//2 for i in range(k))

# Certify ONE-oriented seed bounds rather than assuming that the exact
# reflective numbers from Table 8 guarantee each orientation separately.
ordered = {2:3}
for k,m,sec in [(3,5,2),(4,8,3),(5,10,4),(6,13,6),(7,15,10),(8,18,15)]:
    U = range(m)
    E = {p:i for i,p in enumerate(combinations(U,2),1)}
    A = [[-E[a,b],-E[b,c],-E[a,c]] for a,b,c in combinations(U,3)]
    p = zig(k)
    for t in combinations(U,k):
        A.append([E[tuple(sorted((t[a],t[b])))] for a,b in zip(p,p[1:])])
    with Solver(name='g4', bootstrap_with=A, with_proof=True) as S:
        ans = solve(S,sec)
        print("ordered seed",k,m,"status",ans,flush=True)
        if ans is False:
            print("seed RUP",verify(A,S.get_proof()),flush=True)
            ordered[k] = m

U = range(20)
pairs = list(combinations(U,2))
pool = IDPool()
E = {p:pool.id() for p in pairs}
def e(a,b): return E[min(a,b),max(a,b)]
F = [[-e(a,b),-e(b,c),-e(a,c)] for a,b,c in combinations(U,3)]
def neg(x): return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])
def cap(xs,n):
    n -= sum(x is True for x in xs)
    xs = [x for x in xs if type(x) is not bool]
    if n < 0: F.append([])
    elif n < len(xs):
        F.extend(CardEnc.atmost(xs,n,vpool=pool,encoding=EncType.seqcounter).clauses)
for a in U:
    cap([e(a,b) for b in U if a!=b],8)

def step(skip,edge,tail):
    z=pool.id()
    add(neg(skip),z); add(edge,neg(tail),z)
    add(-z,skip,-edge); add(-z,skip,tail)
    return z

@lru_cache(None)
def inner(h,i,j,k):
    if j-i+1<k: return False
    if k==1: return True
    head = j if h==0 else i
    tail = inner(1-h,i+1-h,j-h,k-1)
    z = step(inner(h,i+h,j-1+h,k),e(i,j),tail)
    add(-z,inner(h,i,j,k-1))
    # Two viable landings joined by a blue edge cannot both be blue
    # neighbors of the current start.
    for b in (range(i+k-1,j) if h==0 else range(i+1,j-k+2)):
        other = inner(1,i+1,b,k-1) if h==0 else inner(0,b,j-1,k-1)
        add(-e(b,head),neg(tail),neg(other),z)
    return z

@lru_cache(None)
def outer(h,i,j,t):
    # Current vertex i (h=0) or j (h=1); first step is outside [i,j].
    if t==0: return True
    first,second = (19-j,i) if h==0 else (i,19-j)
    if first < (t+1)//2 or second < t//2: return False
    a,b = (i,j+1) if h==0 else (i-1,j)
    tail = outer(1-h,a,b,t-1)
    z = step(outer(h,a,b,t),e(a,b),tail)
    for v in (range(b+1,20) if h==0 else range(a)):
        other = outer(1,i,v,t-1) if h==0 else outer(0,v,j,t-1)
        add(-e(v,b if h==0 else a),neg(tail),neg(other),z)
    return z

for i,j in pairs:
    for h in (0,1):
        add(neg(inner(h,i,j,9)))
        for k in range(2,min(8,j-i+1)+1):
            add(neg(inner(h,i,j,k)),neg(outer(h,i,j,9-k)))

# If m vertices force a specified P_k orientation, m-k+1 extendible
# starts followed by ANY k-1 vertices force a P9. No assumption on
# colors within the selected m-subset is made.
for k,m in ordered.items():
    for j in range(m-1,20):
        cap([outer(0,i,j,9-k) for i in range(j-k+2)],m-k)
        cap([outer(1,19-j,19-i,9-k) for i in range(j-k+2)],m-k)
        cap([neg(inner(0,i,j,k)) for i in range(j-k+2)],m-k)
        cap([neg(inner(1,19-j,19-i,k)) for i in range(j-k+2)],m-k)

# For reflective seed bounds either orientation suffices. Forbid an
# m-subsequence whose every eligible start extends in its own direction.
for k,m in [(3,5),(4,7),(5,10),(6,12),(7,15),(8,17)]:
    for i in range(21-m):
        for j in range(i+m-1,20):
            prev=[True]+[False]*m
            for v in range(i,j+1):
                cur=prev.copy()
                for r in range(max(1,m-(j-v)),min(m,v-i+1)+1):
                    tests=[prev[r-1]]
                    if r<=m-k+1: tests.append(outer(0,v,j,9-k))
                    if r>=k: tests.append(outer(1,i,v,9-k))
                    if any(x is False for x in tests): continue
                    tests=[x for x in tests if x is not True]
                    if r==m:
                        add(*(neg(x) for x in tests))
                    elif prev[r] is False and len(tests)<=1:
                        cur[r]=tests[0] if tests else True
                    elif prev[r] is not True:
                        z=pool.id()
                        add(neg(prev[r]),z)
                        add(*(neg(x) for x in tests),z)
                        cur[r]=z
                prev=cur

# Saturation. Every red pair has a blue common neighbor.
for a,b in pairs:
    row=[]
    for v in U:
        if v in (a,b): continue
        z=pool.id()
        F.extend([[-z,e(a,v)],[-z,e(b,v)]])
        row.append(z)
    F.append([e(a,b)]+row)

patterns=[(0,)+p for p in permutations(range(1,5)) if p[0]<p[-1]]
cycles=[{tuple(sorted((p[i-1],p[i]))) for i in range(5)} for p in patterns]
X={r:{v:pool.id() for v in range(r,r+16)} for r in range(1,5)}
for r,row in X.items():
    F.append(list(row.values()))
    F.extend([[-x,-y] for x,y in combinations(row.values(),2)])
    if r>1:
        F.extend([[-x,-y] for a,x in X[r-1].items() for b,y in row.items() if a>=b])
print("verified ordered bounds",ordered,"common CNF",pool.top,len(F),flush=True)

def case(c):
    A=F.copy()
    for r,s in combinations(range(5),2):
        sign=1 if (r,s) in cycles[c] else -1
        for a in (X[r] if r else [0]):
            for b in X[s]:
                if a<b:
                    A.append(([-X[r][a]] if r else [])+[-X[s][b],sign*e(a,b)])
    return A

def recount(model):
    blue={p for p in pairs if E[p] in model}
    red=[0,0]; ns=nt=tri=0
    for s in combinations(U,9):
        ns+=1
        for h,t in enumerate((s,s[::-1])):
            p=(t[0],t[8],t[1],t[7],t[2],t[6],t[3],t[5],t[4])
            red[h]+=all(tuple(sorted(uv)) not in blue for uv in zip(p,p[1:]))
    for a,b,c in combinations(U,3):
        nt+=1; tri+=((a,b) in blue and (b,c) in blue and (a,c) in blue)
    print("BLUE",sorted(blue),"nine-subsets/triples/direct/reflected/triangles",
          ns,nt,*red,tri,flush=True)
    assert (ns,nt,*red,tri)==(167960,1140,0,0,0)

for c in (0,9,3,11):
    left=218-(monotonic()-start)
    if left<5: break
    A=case(c)
    with Solver(name='g4',bootstrap_with=A,with_proof=True) as S:
        ans=solve(S,min(56,left))
        print("unrestricted rooted pattern",c,patterns[c],"clauses",len(A),
              "status",ans,"conflicts",S.accum_stats()['conflicts'],flush=True)
        if ans is True:
            recount(set(S.get_model())); break
        if ans is False:
            print("verified pattern RUP",verify(A,S.get_proof()),flush=True)
```
