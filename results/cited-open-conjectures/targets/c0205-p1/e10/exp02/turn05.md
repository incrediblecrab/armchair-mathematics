```python
import itertools, random, time
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Fix one bag as bidirected K4,4, with all eight directed links incident
# to its four ports. Allow an ARBITRARY digraph on the other 7 or 8
# vertices. Its four outgoing ports P and four incoming ports Q need
# not coincide. Target shuffle orders by finding minimal hitting sets;
# each resulting seed is also checked by shuffled greedy deletion.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def transpose(a):
    t = [0]*len(a)
    for i,r in enumerate(a):
        for j in bits(r):
            t[j] |= 1 << i
    return t

def build(b,h):
    P = set(range(4))
    Q = set(range(h)) | set(range(4,8-h))
    assert len(Q)==4 and len(P & Q)==h
    pairs = [(i,j) for i in range(b) for j in range(b) if i!=j]
    idx = {e:k for k,e in enumerate(pairs)}
    full = (1<<b)-1
    cuts = set()
    # The fixed bag remains strong after any <=3 deletions, so it lies
    # entirely on one side of any surviving one-way cut. If X in the
    # variable bag is opposite it, |X intersect P| external heads must
    # be deleted. All other available deletions can be spent locally.
    for rev,ports in [(False,P),(True,Q)]:
        for X in range(1,1<<b):
            p = (X & mask(ports)).bit_count()
            if p==4:
                continue
            outs = full ^ X
            for z in itertools.combinations(bits(outs),3-p):
                Y = outs ^ mask(z)
                assert Y
                C = mask(idx[(j,i) if rev else (i,j)] for i in bits(X) for j in bits(Y))
                cuts.add(C)
    minimal = []
    for C in sorted(cuts,key=lambda c:(c.bit_count(),c)):
        if not any((c & C)==c for c in minimal):
            minimal.append(C)
    solver = Solver(name='g4')
    nv = len(pairs)
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    covering = [[] for _ in pairs]
    for C in minimal:
        vs = [j+1 for j in bits(C)]
        solver.add_clause(vs)
        w = fresh()
        for v in vs:
            covering[v-1].append(w)
        for v,z in itertools.combinations(vs,2):
            solver.add_clause([-w,-v,-z])
    for j,L in enumerate(covering):
        solver.add_clause([-(j+1)]+L)
    # The fixed bag contributes exactly 8 high copies. The variable bag
    # must therefore have >=b high copies to pass the count filter.
    highs = []
    for rev,ports in [(False,P),(True,Q)]:
        for i in range(b):
            d = fresh()
            highs.append(d)
            vs = [1+idx[(j,i) if rev else (i,j)] for j in range(b) if j!=i]
            k = 5-int(i in ports)
            for L in itertools.combinations(vs,len(vs)-k+1):
                solver.add_clause([-d,*L])
    enc = CardEnc.atleast(highs,bound=b,top_id=nv,encoding=EncType.seqcounter)
    nv = enc.nv
    solver.append_formula(enc.clauses)
    # Lex leaders for transpositions preserving P,Q. These only break
    # symmetry; after a hit we block its whole labeled orbit.
    groups = [[i for i in range(b) if (i in P,i in Q)==typ]
              for typ in itertools.product((False,True),repeat=2)]
    for group in groups:
        for i,j in itertools.combinations(group,2):
            perm = list(range(b))
            perm[i],perm[j] = j,i
            eq = None
            for k,(u,v) in enumerate(pairs):
                x,y = k+1,idx[perm[u],perm[v]]+1
                if x==y:
                    continue
                pre = [] if eq is None else [-eq]
                solver.add_clause(pre+[-x,y])
                nxt = fresh()
                solver.add_clause(pre+[-x,-y,nxt])
                solver.add_clause(pre+[x,y,nxt])
                eq = nxt
    return dict(b=b,h=h,P=P,Q=Q,pairs=pairs,groups=groups,cuts=minimal,s=solver,
                orbits=0,labeled=0,hist=Counter(),finished=False)

def orbit(rows,groups):
    b = len(rows)
    out = set()
    for parts in itertools.product(*(itertools.permutations(g) for g in groups)):
        p = list(range(b))
        for g,z in zip(groups,parts):
            for i,j in zip(g,z):
                p[i]=j
        a = [0]*b
        for i,r in enumerate(rows):
            a[p[i]]=mask(p[j] for j in bits(r))
        out.add(tuple(a))
    return out

def assemble(local,P,Qorder):
    b = len(local)
    a = list(local)+[15<<(b+4)]*4+[15<<b]*4
    for j,i in enumerate(sorted(P)):
        a[i] |= 1<<(b+j)
    for j,i in enumerate(Qorder):
        a[b+j] |= 1<<i
    return a

pop=np.array([i.bit_count() for i in range(1<<16)],dtype=np.int16)
def repair(a):
    n=len(a)
    t=transpose(a)
    G=[r | (1<<i) for i,r in enumerate(a)]
    N=np.zeros(1<<n,dtype=np.uint32)
    for i,r in enumerate(G):
        k=1<<i
        N[k:2*k]=N[:k]|r
    p=pop[:len(N)]
    valid=(p>0)&(p<=n-4)
    gap=pop[N]-p-4
    assert np.all(gap[valid]>=0)
    tight=np.flatnonzero(valid&(gap==0))
    R=mask(i for i in range(n) if not np.any(
        ((tight & (1<<i))!=0)&((tight & t[i])==0)))
    L=mask(i for i,r in enumerate(t) if r.bit_count()==4)
    assert not R&L and all(a[i].bit_count()>4 for i in bits(R))
    adj=[0 if R&(1<<i) else r&~R&(~L if a[i].bit_count()==4 else -1)
         for i,r in enumerate(G)]
    own=[-1]*n
    def aug(i,seen):
        for j in bits(adj[i]):
            if j in seen:
                continue
            seen.add(j)
            if own[j]<0 or aug(own[j],seen):
                own[j]=i
                return True
        return False
    m=sum(aug(i,set()) for i in range(n))
    d=n-R.bit_count()-m
    U=mask(i for i in range(n) if not R&(1<<i) and i not in own)
    while True:
        V=0
        for i in bits(U):
            V |= adj[i]
        assert all(own[j]>=0 for j in bits(V))
        W=U|mask(own[j] for j in bits(V))
        if W==U:
            break
        U=W
    assert U.bit_count()-V.bit_count()==d
    return d,list(bits(R)),[(i,j) for j,i in enumerate(own) if i>=0],list(bits(U)),list(bits(V))

def reach(a,i,av):
    seen=x=1<<i
    while x:
        y=0
        for u in bits(x):
            y |= a[u]
        x=y&av&~seen
        seen |= x
    return seen

def certify(a):
    n=len(a)
    t=transpose(a)
    full=(1<<n)-1
    ss=[mask(z) for k in range(4) for z in itertools.combinations(range(n),k)]
    for s in ss:
        av=full^s
        u=next(bits(av))
        assert reach(a,u,av)==reach(t,u,av)==av
    w=[]
    for u,row in enumerate(a):
        for v in bits(row):
            a[u]=row^(1<<v)
            s=(a[u] if row.bit_count()==4 else t[v]^(1<<u) if t[v].bit_count()==4
               else next(s for s in ss if not s&((1<<u)|(1<<v)) and
                         not reach(a,u,full^s)&(1<<v)))
            assert s.bit_count()<=3 and not s&((1<<u)|(1<<v))
            assert not reach(a,u,full^s)&(1<<v)
            w.append((u,v,s))
            a[u]=row
    return len(ss),w

def process(st,rows,best):
    b,P,Q=st['b'],st['P'],st['Q']
    E=mask(k for k,(i,j) in enumerate(st['pairs']) if rows[i]&(1<<j))
    # Reproduce the seed by greedy deletion from its clique-bag host.
    order=list(range(len(st['pairs'])))
    random.Random(42000000*b+10000*st['h']+st['orbits']).shuffle(order)
    order.sort(key=lambda i:bool(E&(1<<i)))
    g=(1<<len(order))-1
    for i in order:
        z=g^(1<<i)
        if all(z&C for C in st['cuts']):
            g=z
    assert g==E
    for q in itertools.permutations(sorted(Q)):
        a=assemble(rows,P,q)
        t=transpose(a)
        low=sum(r.bit_count()==4 for r in a+t)
        assert low<=len(a)
        d,R,M,U,V=repair(a)
        st['hist'][d]+=1
        if b not in best or d<best[b][0]:
            c,w=certify(a)
            best[b]=(d,st['h'],rows,q,a,low,R,M,U,V,c,len(w))
            print("new best (d,overlap,localRows,returnHeads,outmasks,low,R,M,U,V,checks,arcs)",
                  best[b],flush=True)
        if d==0:
            pm=dict(M+[(i,i) for i in R])
            n=len(a)
            D=[mask(j for j in range(n) if i!=j and
                    (a[i]|(1<<i)) & (1<<pm[j])) for i in range(n)]
            assert all(min(r.bit_count(),z.bit_count())>=4 and
                       max(r.bit_count(),z.bit_count())>4 for r,z in zip(D,transpose(D)))
            print("COUNTEREXAMPLE",pm,D,certify(D),flush=True)
            return True
    return False

def run():
    start=time.monotonic()
    work=[build(b,h) for b in (7,8) for h in range(8-b,5)]
    # Sanity-check the clean 8+8 control against the independent cut CNF.
    st=work[-1]
    ctl=[240]*4+[15]*4
    assumptions=[k if ctl[i]&(1<<j) else -k
                 for k,(i,j) in enumerate(st['pairs'],1)]
    assert st['s'].solve(assumptions=assumptions)
    best={}
    while time.monotonic()-start<225 and any(not s['finished'] for s in work):
        for st in work:
            if st['finished']:
                continue
            s=st['s']
            s.conf_budget(1800)
            res=s.solve_limited()
            if res is False:
                st['finished']=True
                continue
            if res is None:
                continue
            b=st['b']
            vals=set(s.get_model())
            rows=[0]*b
            for k,(i,j) in enumerate(st['pairs'],1):
                if k in vals:
                    rows[i] |= 1<<j
            if process(st,tuple(rows),best):
                return
            orb=orbit(rows,st['groups'])
            st['orbits']+=1
            st['labeled']+=len(orb)
            for a in sorted(orb):
                s.add_clause([-k if a[i]&(1<<j) else k
                              for k,(i,j) in enumerate(st['pairs'],1)])
            if time.monotonic()-start>=225:
                break
    for st in work:
        print("order/portOverlap",st['b']+8,st['h'],"minimal cut constraints",len(st['cuts']),
              "passing local orbits",st['orbits'],"labeled for fixed P,Q",st['labeled'],
              "exhausted",st['finished'],"24 wirings per orbit, deficiencies",
              sorted(st['hist'].items()),flush=True)
        st['s'].delete()
run()
```
