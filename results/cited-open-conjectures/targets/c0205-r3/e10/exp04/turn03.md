```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Exhaust the uniform (3,4)/(4,3), q=3 slice of the planted k=3 family
# as far as the budgets permit. Reversal preserves s and swaps the colors.
n=14
V=(1<<n)-1
def mask(g): return sum(1<<i for i in g)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def zone(i): return (i>=5)+(i>=8)
def layouts(s):
    l=5-s
    p=tuple(list(range(l))+list(range(5,5+s))+list(range(l,5))+
            list(range(8,11-s))+list(range(5+s,8))+list(range(11-s,14)))
    groups={}
    for i,c in enumerate(p):
        groups.setdefault((zone(i),zone(c)),[]).append(i)
    for ns in product(*(range(1+len(g)) for g in groups.values())):
        if sum(ns)!=7: continue
        d=dict(zip(groups,ns))
        rev=tuple(len(g)-d[y,x] for (x,y),g in groups.items())
        if ns>rev: continue
        yield p,mask(i for g,a in zip(groups.values(),ns) for i in g[:a]),1+(ns!=rev)

def formula(p,L):
    B=V^L
    pool=IDPool()
    f=[]
    def card(xs,lo,hi):
        if len(xs)<lo: f.append([]); return
        if lo: f.extend(CardEnc.atleast(xs,bound=lo,vpool=pool).clauses)
        if hi<len(xs):
            enc=EncType.pairwise if hi==1 else EncType.seqcounter
            f.extend(CardEnc.atmost(xs,bound=hi,vpool=pool,encoding=enc).clauses)
    E={(x,y):pool.id(('e',x,y)) for x in range(n) for y in range(n)
       if x!=y and abs(zone(x)-zone(p[y]))<=1}
    for x in range(n):
        d=4-int(bool(L>>x&1))
        card([z for (i,j),z in E.items() if i==x],d,d)
        d=3+int(bool(L>>x&1))
        card([z for (i,j),z in E.items() if j==x],d,d)
    ll={(i,j):z for (i,j),z in E.items() if (L>>i&B>>j)&1}
    card(list(ll.values()),3,3)
    for x in range(n):
        for h in (0,1): card([z for e,z in ll.items() if e[h]==x],0,1)
    heavy={(i,j):[] for (i,j) in E if (B>>i&L>>j)&1}

    # For q=3 a heavy cut must have U contained in B, or W contained
    # in A: otherwise U intersect A needs 3-|S intersect A| low-low
    # arcs leaving it, and W intersect B needs another 3-|S intersect B|.
    # Encode ALL such tight shores, without assuming block-local witnesses.
    for dual in (False,True):
        T={(j,i) if dual else (i,j):z for (i,j),z in E.items()}
        G=L if dual else B
        H=V^G
        g=list(bits(G))
        allowed=[mask(j for j in range(n) if (x,j) in T) for x in range(n)]
        incoming=[mask(x for x in range(n) if (x,j) in T) for j in range(n)]
        hits={}
        def hit(I,c):
            key=(I,c)
            if key not in hits:
                xs=[T[x,c] for x in bits(I&incoming[c])]
                if len(xs)<2: z=xs[0] if xs else 0
                else:
                    z=pool.id()
                    f.extend([[-v,z] for v in xs])
                    f.append([-z]+xs)
                hits[key]=z
            return hits[key]
        for size in range(2,8):
            for ii in combinations(g,size):
                I=mask(ii)
                # If only the three external targets K can be reached,
                # every row in I needs four arcs into I+K. A column in
                # G outside I+K needs 3 arcs from outside I, at least
                # two from G. At most three columns can need the third
                # one from H. Apply the same column bound also to I,
                # whenever appropriate (only outside I+K here).
                possible={}
                for kk in combinations(bits(V^I),3):
                    K=mask(kk)
                    if not K&H: continue
                    N=I|K
                    if any((allowed[x]&N).bit_count()<4 for x in ii): continue
                    rem=G&~N
                    caps=[(incoming[j]&G&~I).bit_count() for j in bits(rem)]
                    if min(caps,default=3)<2 or caps.count(2)>3: continue
                    if any((incoming[j]&~I).bit_count()<4 for j in bits(H&~K)): continue
                    for c in bits(K&H):
                        contacts=I&incoming[c]
                        must=mask(x for x in bits(contacts)
                                  if (allowed[x]&N).bit_count()==4)
                        if must.bit_count()>1: continue
                        for x in bits(must or contacts):
                            if (incoming[c]&~I).bit_count()<3: continue
                            possible[x,c]=True
                if not possible: continue
                zs=[h for c in bits(V^I) if (h:=hit(I,c))]
                card(zs,3,len(zs))
                tight=pool.id()
                if len(zs)>3:
                    f.extend([[-tight]+cl for cl in
                             CardEnc.atmost(zs,bound=3,vpool=pool).clauses])
                for x,c in possible:
                    z=hit(I^(1<<x),c)
                    w=tight
                    if z:
                        w=pool.id()
                        f.append([-w,tight])
                        f.append([-w,-z])
                    heavy[(c,x) if dual else (x,c)].append(w)
    for e,ws in heavy.items(): f.append([-E[e]]+ws)
    return f,E

def cuts(a):
    # Return all violated shores of the matrix expansion condition,
    # or certificates for ALL arcs (including light ones).
    N=[0]*(1<<n)
    fail=[]
    cert={}
    for I in range(1,1<<n):
        b=I&-I
        H=N[I]=N[I^b]|a[b.bit_length()-1]
        if I.bit_count()>n-3: continue
        d=H.bit_count()-I.bit_count()
        if d<3: fail.append((I,H))
        if d==3:
            for x in bits(I):
                for y in bits(a[x]&~N[I^(1<<x)]&~I):
                    cert.setdefault((x,y),I)
    return fail,cert

def test(p,L,budget):
    f,E=formula(p,L)
    with Solver(name='cadical195',bootstrap_with=f) as sol:
        while True:
            sol.conf_budget(budget)
            v=sol.solve_limited()
            if v is not True: return str(v)
            pos=set(sol.get_model())
            a=[1<<x for x in range(n)]
            for (x,y),z in E.items():
                if z in pos: a[x]|=1<<y
            fail,cert=cuts(a)
            if not fail:
                assert len(cert)==49
                mat=[mask(p[j] for j in bits(m)) for m in a]
                print("HIT k=3 matrix",mat,"p",p,"cert (x,c,I)",
                      [(x,p[y],I) for (x,y),I in sorted(cert.items())],flush=True)
                raise SystemExit
            for I,H in fail:
                sol.add_clause([z for (x,y),z in E.items() if I>>x&1 and not H>>y&1])

start=monotonic()
todo=[]
for s in (1,2):
    todo.extend((s,p,L,w) for p,L,w in layouts(s))
print("reversal-reduced layouts", len(todo), "weighted",sum(t[-1] for t in todo),flush=True)
# Interleave the two splits so a timeout does not leave either untested.
todo.sort(key=lambda t:(t[2],t[0]))
stats=Counter()
for budget in (1000,5500,25000):
    pending=[]
    for j,(s,p,L,w) in enumerate(todo):
        if monotonic()-start>265:
            pending.extend(todo[j:])
            break
        v=test(p,L,budget)
        if v=='False': stats[s,'excluded']+=w
        else: pending.append((s,p,L,w))
    todo=pending
    print("budget",budget,"excluded weighted",dict(stats),
          "remaining representatives",len(todo),
          "remaining weighted",sum(t[-1] for t in todo),
          "remaining L by split",[(s,[t[2] for t in todo if t[0]==s]) for s in (1,2)],
          "seconds",round(monotonic()-start,1),flush=True)
    if not todo or monotonic()-start>265: break
```
