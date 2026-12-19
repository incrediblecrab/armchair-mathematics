```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# In the 210 branch every slot is occupied. Search over its slot owners
# in *all* orders of each graph tested. Thus distance from the seed below
# is unordered edge-exchange distance, not distance in one fixed order.
start = monotonic()
V = tuple(range(25))
pairs = tuple(combinations(V, 2))
idx = {ab:i for i,ab in enumerate(pairs)}
ALL = (1 << 25)-1
seed = (0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0c << 24) | 0xffddc0
assert seed.bit_count() == 210

def adj(red):
    ns = [0]*25
    for i,(a,b) in enumerate(pairs):
        if not (red >> i & 1):
            ns[a] |= 1 << b
            ns[b] |= 1 << a
    return ns

def verts(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def ordered_mask(q, N):
    return sum(1 << i for i,(a,b) in enumerate(pairs) if not (N[q[a]] >> q[b] & 1))

def verify(q, N):
    red = ordered_mask(q, N)
    k = sum(all(red >> idx[ab] & 1 for ab in combinations(s,2)) for s in combinations(V,5))
    a = sum(not any(red >> idx[ab] & 1 for ab in ((i,n),(j,n),(j,m),(h,m),(h,l)))
            for i,j,h,l,m,n in combinations(V,6))
    assert red.bit_count()==210 and a==0
    return hex(red),k,a

def order(red, budget):
    N = adj(red)
    assert sum(x.bit_count() for x in N)==180
    q=[]; before=[0]*25; outer=[0]*25
    nodes=0; branches=[]

    # At a prefix ending before column f, "seen" means c already has a
    # blue cd with c<d<f. A row b is dead precisely when b< c<d<e<f
    # has already supplied be,ce,cd. The column's greatest seen blue
    # neighbour is its S owner. Every hit strictly below S becomes dead.
    #
    # Exact AP check: when b dies, outer[b] contains every vertex f
    # still to its right with bf and some earlier af blue (strict a<b).
    # If any such f remains unplaced after the killing column, no order
    # of the remaining vertices can work. This is the U_b>e test.
    #
    # A hit has a first-use tag F, last-seen-in-column tag S, first-death
    # tag K, or already-dead tag D. Every hit has >=1 tag. In an AP-free
    # order there is at most one D per column, necessarily its first hit.
    # Capacities F,S,K,D are 24,23,22,21 (gaps >=1,2,3,4). At 90 hits
    # every eligible slot is occupied and no hit has two tags.
    def dfs(P, seen, dead, covered):
        nonlocal nodes
        nodes += 1
        if nodes > budget: return None
        if P==ALL: return tuple(q)
        j=len(q)+1
        rem=ALL^P
        options=rem
        if j==2: options &= N[q[0]]
        if j>=3: options &= covered
        for v in verts(options):
            bit=1<<v
            rest=rem^bit
            hits=N[v]&P
            ds=hits&dead
            if ds.bit_count()!=int(j>=5):continue
            if ds and before[ds.bit_length()-1]&hits:continue
            sh=hits&seen
            if bool(sh)!=(j>=3):continue
            killed=0
            if sh:
                s=next(x for x in reversed(q) if sh>>x&1)
                if dead>>s&1:continue   # DS double tag
                killed=hits & before[s] & ~dead
                if killed&~seen:continue # FK double tag
                if any(outer[b]&rest for b in verts(killed)):continue
            nd=dead|killed
            ns=seen|hits
            # A row still lacking its F and/or K needs distinct future
            # blue neighbours for each remaining slot. Check this before
            # entering the child, including the newly placed row v.
            ok=True
            for i,b in enumerate(q):
                need=int(i<24 and not(ns>>b&1))+int(i<22 and not(nd>>b&1))
                if need and (N[b]&rest).bit_count()<need:
                    ok=False;break
            if not ok or (N[v]&rest).bit_count()<int(j<=24)+int(j<=22):continue
            before[v]=P
            outer[v]=N[v]&covered&rest
            q.append(v)
            old=nodes
            result=dfs(P|bit,ns,nd,covered|N[v])
            q.pop()
            if j==1:branches.append((v,nodes-old,result is False))
            if result is not False:return result
        return False

    res=dfs(0,0,0,0)
    return res,nodes,branches

# Positive control from the all-occupied experiment; arbitrary relabelling
# prevents the control from succeeding just by reading the original order.
control=int('9306e8f1ccfd9ddbf96ffdfa17da5efadbff3fff397fff6fffc3ffdc2fff1dfffe707ffac0',16)
# First check the known order directly with the same DFS transitions by
# letting the original ascending order be its first search path.
oq,nodes,_=order(control,10000)
assert oq is not None and oq is not False
print('full-slot order control',verify(oq,adj(control)),'DFS nodes',nodes,flush=True)
q0=tuple((7*i+3)%25 for i in V)
permuted=ordered_mask(q0,adj(control))
oq,nodes,_=order(permuted,120000)
if isinstance(oq,tuple):
    print('relabeled control',verify(oq,adj(permuted)),'nodes',nodes,flush=True)
else:
    assert oq is None
    print('relabeled control order budget reached',nodes,flush=True)

P=IDPool()
B={ab:P.id() for ab in pairs}
F=P.id()
C=[[-F]]
def OR(*xs):
    xs=tuple(x for x in xs if x!=F)
    if not xs:return F
    if -F in xs:return -F
    if len(xs)==1:return xs[0]
    z=P.id()
    C.append([-z,*xs]);C.extend([[z,-x] for x in xs])
    return z
def AND(a,b):return -OR(-a,-b)
def thresholds(xs,cap):
    T=[-F]+[F]*cap
    for x in xs:
        T=[-F]+[OR(T[k],AND(x,T[k-1])) for k in range(1,cap+1)]
    return T
def am(xs,k):
    C.extend(CardEnc.atmost(xs,bound=k,vpool=P).clauses)

seedN=adj(seed)
over=sum(max(0,7-z.bit_count()) for z in seedN)
print('seed red degrees',dict(sorted(Counter(24-z.bit_count() for z in seedN).items())),
      'necessary exchange lower bound',(over+1)//2,flush=True)
for v in V:
    inc=[x for ab,x in B.items() if v in ab]
    am([-x for x in inc],17)
    am(inc,12)
for s in combinations(V,5):
    C.append([B[ab] for ab in combinations(s,2)])
# A blue six-clique precludes every order, independently of any slot test.
for s in combinations(V,6):
    C.append([-B[ab] for ab in combinations(s,2)])
lost=thresholds([-B[ab] for i,ab in enumerate(pairs) if not(seed>>i&1)],13)
gain=thresholds([B[ab] for i,ab in enumerate(pairs) if seed>>i&1],13)
ph=[-B[ab] if seed>>i&1 else B[ab] for i,ab in enumerate(pairs)]
print('unordered edit generator',P.top,len(C),'vars/clauses',flush=True)

def root_types(N):
    # Report all eligible template orbits of this graph, with coloured
    # root masks canonicalized as in the log. No seed root is fixed.
    from itertools import permutations
    maps=[[sum((1<<q[i]) for i in range(4) if m>>i&1) for m in range(16)]
          for q in permutations(range(4))]
    freq=Counter()
    for q in combinations([v for v in V if N[v].bit_count()==7],4):
        if any(N[a]>>b&1 for a,b in combinations(q,2)):continue
        masks=[sum((N[v]>>r&1)<<i for i,r in enumerate(q)) for v in V if v not in q]
        assert 0 not in masks
        seq=min(tuple(sorted(z[x] for x in masks)) for z in maps)
        freq[''.join('%x'%x for x in seq)]+=1
    return dict(freq)

def replay(form,raw,deadline):
    h=sha256();cnt=0
    with Glucose4(bootstrap_with=form) as ck:
        for line in raw:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            assert not ck.propagate(assumptions=[-x for x in c])[0]
            ck.add_clause(c);cnt+=1;h.update((line+'\n').encode())
            if cnt%500==0 and monotonic()>deadline:
                return None
        assert not ck.propagate()[0]
    return cnt,h.hexdigest()

for d in range(max(1,(over+1)//2),13):
    if monotonic()-start>244:break
    begin=monotonic()
    form=C+[[lost[d]],[-lost[d+1]],[gain[d]],[-gain[d+1]]]
    blocks=[];tested=Counter();digest=sha256()
    unresolved=[];finished=False;raw=None;largest=0
    with Glucose4(bootstrap_with=form,with_proof=True) as s:
        s.set_phases(ph)
        while monotonic()-begin<42 and monotonic()-start<252 and len(blocks)<3000:
            s.conf_budget(22000)
            res=s.solve_limited()
            if res is None:
                tested['generator budget']+=1
                continue
            if res is False:
                finished=True;raw=s.get_proof() or [];break
            pos=set(s.get_model())
            red=sum(1<<i for i,ab in enumerate(pairs) if B[ab] not in pos)
            assert red.bit_count()==210 and (red^seed).bit_count()==2*d
            N=adj(red)
            # If a definite red pair has 13 common red neighbours, its
            # order is already impossible by the supplied R(3,6)<=13.
            # Block the specific obstruction, without blocking other
            # graphs that happen to have the same red pair.
            cut=None
            for a,b in pairs:
                if N[a]>>b&1:continue
                common=(ALL ^ (N[a]|N[b]|(1<<a)|(1<<b)))
                if common.bit_count()>=13:
                    qs=list(verts(common))[:13]
                    cut=[B[a,b]]+[B[tuple(sorted((v,r)))] for v in qs for r in (a,b)]
                    tested['13-common obstruction']+=1
                    break
            if cut is None:
                q,nodes,branches=order(red,95000)
                largest=max(largest,nodes)
                if isinstance(q,tuple):
                    obj=verify(q,N)
                    assert obj[1:]==(0,0)
                    print('VERIFIED 25-vertex degree-17 avoider',obj,'exchange',d,
                          'order (0-based)',q,'root orbits',root_types(N),flush=True)
                    raise SystemExit
                if q is None:
                    unresolved.append(red);tested['order budget']+=1
                else:
                    tested['all orders excluded']+=1
                    digest.update((hex(red)+':'+repr(branches)+'\n').encode())
                    if tested['all orders excluded']==1:
                        print('order exclusion sample',d,hex(red),'eligible roots',root_types(N),
                              'DFS nodes by first vertex',branches,flush=True)
                cut=[B[ab] if red>>i&1 else -B[ab] for i,ab in enumerate(pairs) if (red^seed)>>i&1]
            blocks.append(cut);s.add_clause(cut)
    proof=None
    if finished and monotonic()-start<262:
        proof=replay(form+blocks,raw,min(start+280,monotonic()+13))
    print('all-order exchange shell',d,'exhausted',finished,'checked generator RUP',proof,
          'branches',dict(tested),'largest DFS',largest,'closed-DFS sha256',digest.hexdigest(),
          'unclosed graph sample',[hex(m) for m in unresolved[:2]],'elapsed',round(monotonic()-start,1),flush=True)
    if unresolved and len(unresolved)>=10:break
```
