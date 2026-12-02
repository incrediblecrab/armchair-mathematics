```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# Exhaust the six-pentagon quotients, including parallel joins. A chord
# creates a triangle, and three parallel joins give a cyclic cut of size
# at most four around two pentagons.
q, n = 6, 30
V = range(q)
pairs = list(combinations(V, 2))
pid = {e:i for i,e in enumerate(pairs)}
def edge(a,b):
    return (a,b) if a<b else (b,a)

def matrices(i, need, rows):
    if i == q-1:
        if need[i] == 0:
            yield rows
        return
    for row in product(range(3), repeat=q-i-1):
        if sum(row) != need[i]:
            continue
        rem = tuple(a-b for a,b in zip(need[i+1:],row))
        if all(0 <= a <= 2*(q-i-2) for a in rem):
            yield from matrices(i+1, need[:i+1]+rem, rows+row)

P = list(permutations(V))
images = [tuple(pid[edge(p[a],p[b])] for a,b in pairs) for p in P]
def quotients():
    seen = set()
    for m in matrices(0,(5,)*q,()):
        if m in seen:
            continue
        seen.update(tuple(m[j] for j in im) for im in images)
        if all(sum(m[k] for k,(u,v) in enumerate(pairs) if (u in S)!=(v in S))>=5
               for size in (1,2,3) for subset in combinations(V,size) for S in [set(subset)]):
            yield m

def canon(p):
    p=tuple(p)
    return min(a[i:]+a[:i] for a in (p,p[::-1]) for i in range(5))
orders = sorted({canon(p) for p in permutations(range(5))})
oi = {p:i for i,p in enumerate(orders)}
triples = list(product(range(12),repeat=3))
N = len(triples)
ALL = (1<<N)-1
def triple_id(t):
    return 144*t[0]+12*t[1]+t[2]
def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low

localpairs = list(combinations(range(5),2))
adj = [{edge(p[j],p[(j+1)%5]) for j in range(5)} for p in orders]
amask = [{d:sum(1<<i for i,t in enumerate(triples) if d in adj[t[b]])
          for d in localpairs} for b in range(3)]

# In a proper three-edge-coloring the five join colors at a pentagon
# have multiplicities 3,1,1, with the two singleton ports adjacent.
# Check necessity AND sufficiency directly on a single pentagon.
sig = []
for a,b in localpairs:
    for c,x,y in permutations(range(3)):
        s=[c]*5
        s[a],s[b]=x,y
        sig.append((tuple(s),(a,b),c))
actual=set()
for r in product(range(3),repeat=5):
    if all(r[j-1]!=r[j] for j in range(5)):
        actual.add(tuple(3-r[j-1]-r[j] for j in range(5)))
assert actual == {s for s,d,c in sig if d in adj[oi[(0,1,2,3,4)]]}

def structure(m):
    joins=[(a,b,k) for (a,b),mult in zip(pairs,m) for k in range(mult)]
    inc=[[j for j,(a,b,k) in enumerate(joins) if v in (a,b)] for v in V]
    return joins,inc

def classify(m):
    joins,inc=structure(m)
    avail=[ALL]*N
    # Majority rounding of split pentagons cannot increase a cut:
    # at most two join endpoints move per split pentagon, and at least
    # two rim edges cease crossing. A <=4 cut rounds to a trivial cut
    # of the eligible quotient; its small shore originally had <=4
    # vertices. Hence the only remaining obstruction is a 4-cycle,
    # equivalently simultaneous adjacency at both ends of a double join.
    for (a,b),mult in zip(pairs,m):
        if mult!=2:
            continue
        aa,bb=([i for i,j in enumerate(inc[v]) if joins[j][:2]==(a,b)] for v in (a,b))
        x,y=amask[a%3][tuple(aa)],amask[b%3][tuple(bb)]
        if b<3:
            for i in indices(x&y):
                avail[i]=0
        elif a>=3:
            keep=ALL^(x&y)
            avail=[v&keep for v in avail]
        else:
            for i in indices(x):
                avail[i]&=~y
    eligible=avail[:]
    # Remove a Cartesian product of rotations for every consistent
    # external Tait signature. This preprocessing selects the class-II
    # targets without assuming the displayed 2-factor is optimal.
    tables=[]
    for b in V:
        known=[i for i,j in enumerate(inc[b]) if joins[j][0]<b]
        lookup=defaultdict(list)
        for s,d,c in sig:
            if b==0 and not (c==0 and s[d[0]]==1):
                continue
            lookup[tuple(s[i] for i in known)].append((s,amask[b%3][d]))
        tables.append(([inc[b][i] for i in known],lookup))
    color=[-1]*15
    rects=0
    def visit(b,l,r):
        nonlocal rects
        if b==6:
            rects+=1
            keep=~r
            for i in indices(l):
                avail[i]&=keep
            return
        known,table=tables[b]
        for s,h in table.get(tuple(color[j] for j in known),()):
            for j,c in zip(inc[b],s):
                color[j]=c
            visit(b+1,l&h if b<3 else l,r if b<3 else r&h)
    visit(0,ALL,ALL)
    return eligible,avail,rects

R=[edge(5*b+i,5*b+(i+1)%5) for b in V for i in range(5)]
def realize(t,joins,inc):
    return tuple(sorted(edge(5*a+orders[t[a]].index(inc[a].index(j)),
                             5*b+orders[t[b]].index(inc[b].index(j)))
                        for j,(a,b,k) in enumerate(joins)))

def verify(E,C):
    assert len(E)==len(C)==len(set(E))==45 and set(C)<=set(range(6))
    for c in range(6):
        F={e for e,a in zip(E,C) if a==c}
        U={v for e in F for v in e}
        assert len(U)==2*len(F)
        if c>=2:
            assert {e for e in E if e[0] in U and e[1] in U}==F

def cnf(E,p,weak):
    inc=[set() for _ in range(n)]
    for i,(u,v) in enumerate(E):
        inc[u].add(i)
        inc[v].add(i)
    line=[(inc[u]|inc[v])-{i} for i,(u,v) in enumerate(E)]
    f=[]
    for i,A in enumerate(line):
        row=list(range(1+p*i,1+p*i+p))
        f.append(row)
        f.extend([-a,-b] for a,b in combinations(row,2))
        for j in A.union(*(line[k] for k in A)):
            if j<i:
                f.extend([-1-p*i-c,-1-p*j-c] for c in range(0 if j in A else weak,p))
    return f

def model(f,p):
    with Solver(name='g4',bootstrap_with=f) as s:
        if not s.solve():
            return None
        pos=set(v for v in s.get_model() if v>0)
    return [next(c for c in range(p) if 1+p*i+c in pos) for i in range(45)]

profiles=[]
def six(M):
    E=R+list(M)
    bits=sum(1<<(30*u+v) for u,v in M)
    for mask,mc,rc in profiles:
        if not bits&~mask:
            C=rc+[mc[u] for u,v in M]
            verify(E,C)
            return C,'profile'
    C=model(cnf(E,6,2),6)
    if C is None:
        print("APPARENT UNRESTRICTED FAILURE; needs independent UNSAT proof",E,flush=True)
        raise SystemExit
    verify(E,C)
    strong=[0]*30
    mc=[-1]*30
    for (u,v),c in zip(E,C):
        if c>=2:
            strong[u]|=1<<c
            strong[v]|=1<<c
    for (u,v),c in zip(M,C[30:]):
        mc[u]=mc[v]=c
    mask=sum(1<<(30*u+v) for u,v in combinations(range(30),2)
             if u//5!=v//5 and mc[u]==mc[v] and not strong[u]&strong[v]&~(1<<mc[u]))
    profiles.append((mask,mc,C[:30]))
    return C,'SAT'

def generators(m,joins,inc):
    ji={e:j for j,e in enumerate(joins)}
    maps=[]
    def add(p,ei):
        inv=tuple(p.index(b) for b in V)
        loc=[]
        for b in V:
            perm=[inc[p[b]].index(ei[j]) for j in inc[b]]
            loc.append([oi[canon(perm[i] for i in z)] for z in orders])
        maps.append((inv,loc))
    for p,im in zip(P,images):
        if p!=tuple(V) and all(m[i]==m[j] for i,j in enumerate(im)):
            add(p,[ji[(*edge(p[a],p[b]),k)] for a,b,k in joins])
    for j,(a,b,k) in enumerate(joins):
        if k==1:
            ei=list(range(15))
            ei[j-1],ei[j]=ei[j],ei[j-1]
            add(tuple(V),ei)
    return maps

def take_orbit(i,j,alive,maps):
    stack=[triples[i]+triples[j]]
    alive[i]^=1<<j
    size=0
    while stack:
        t=stack.pop()
        size+=1
        for inv,loc in maps:
            u=tuple(loc[b][t[b]] for b in inv)
            x,y=triple_id(u[:3]),triple_id(u[3:])
            if (alive[x]>>y)&1:
                alive[x]^=1<<y
                stack.append(u)
    return size

start=monotonic()
targets=[]
total=Counter()
for m in quotients():
    eligible,alive,rects=classify(m)
    ne=sum(x.bit_count() for x in eligible)
    nc=sum(x.bit_count() for x in alive)
    code=''.join(map(str,m))
    print("quotient",code,"eligible",ne,"class_II",nc,"Tait_rectangles",rects,flush=True)
    total['quotients']+=1
    total['eligible_rotations']+=ne
    total['class_II_rotations']+=nc
    joins,inc=structure(m)
    for i,y in enumerate(eligible):
        classI=y&~alive[i]
        if classI:
            j=next(indices(classI))
            M=realize(triples[i]+triples[j],joins,inc)
            C,how=six(M)
            assert model(cnf(R+list(M),3,3),3) is not None
            total['class_I_controls_'+how]+=1
            break
    if nc:
        targets.append((m,alive))
print("classification complete",dict(total),flush=True)

# Search every remaining orbit, with the exact unrestricted six-color
# formula or a verified compatible-pair profile. Also measure whether
# exactly one strong rim edge per pentagon suffices.
onebreak=[[1+6*i,2+6*i,271+i] for i in range(30)]+[
    [-271-5*b-i,-271-5*b-j] for b in V for i,j in combinations(range(5),2)]
examples=set()
done=True
for m,alive in targets:
    joins,inc=structure(m)
    maps=generators(m,joins,inc)
    for i in range(N):
        while alive[i]:
            j=next(indices(alive[i]))
            M=realize(triples[i]+triples[j],joins,inc)
            C,how=six(M)
            E=R+list(M)
            assert model(cnf(E,3,3),3) is None
            B=model(cnf(E,6,2)+onebreak,6)
            if B is not None:
                verify(E,B)
                assert all(sum(c>=2 for c in B[5*b:5*b+5])==1 for b in V)
            kind='one_break' if B is not None else 'extra_breaks'
            if kind not in examples:
                print("class-II witness",kind,"M",M,"rim_then_sorted_matching",
                      ''.join(map(str,B if B is not None else C)),flush=True)
                examples.add(kind)
            w=take_orbit(i,j,alive,maps)
            total['class_II_orbits_'+how]+=1
            total[kind+'_orbits']+=1
            total[kind+'_rotations']+=w
            if monotonic()-start>265:
                done=False
                break
        if not done:
            break
    if not done:
        break
print("unrestricted class-II search complete",done,dict(total),flush=True)
```
