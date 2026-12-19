```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Cadical195, Glucose4

# In the full-slot branch, use the *minimum* in "minimum-root template".
# A degree-17 singleton can replace its unique blue root. For each possible
# neighbourhood of that singleton, compute the new template exactly. A
# smaller root excludes the whole row, independently of all other rows
# and independently of the order. Encode allowed rows as reduced tries.
start=monotonic()
V=tuple(range(25))
pairs=tuple(combinations(V,2))
index={ab:k for k,ab in enumerate(pairs)}
def ab(a,b):return (a,b) if a<b else (b,a)
perms=list(permutations(range(4)))
maps=[[sum((1<<q[i]) for i in range(4) if m>>i&1) for m in range(16)] for q in perms]
def hist(seq):return tuple(seq.count(i) for i in range(16))
H={};T=[]
heavy=[m for m in range(1,16) if m.bit_count()>1]
for sz in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
    sing=tuple(1<<j for j in range(4) for _ in range(sz[j]))
    orb=set()
    for h in combinations_with_replacement(heavy,21-len(sing)):
        if all(sum(m>>i&1 for m in h)==7-sz[i] for i in range(4)):
            orb.add(min(tuple(sorted(z[x] for x in sing+h)) for z in maps))
    T.extend(sorted(orb))
for t,seq in enumerate(T):
    for z in maps:H[hist(tuple(z[m] for m in seq))]=t
assert len(T)==18

def build(t):
    M=(0,)*4+T[t]
    p=IDPool()
    B={ij:p.id() for ij in pairs}
    F=p.id()
    C=[[-F]]
    facts={}
    for i,j in pairs:
        if i<4:facts[i,j]=bool(j>=4 and M[j]>>i&1)
        elif M[i]==M[j] and M[i].bit_count()==1:facts[i,j]=True
    for ij,v in facts.items():C.append([B[ij] if v else -B[ij]])
    X={ij:(-F if facts[ij] else F) if ij in facts else x for ij,x in B.items()}
    def OR(xs):
        xs=list(dict.fromkeys(x for x in xs if x!=F))
        if -F in xs:return -F
        if not xs:return F
        if len(xs)==1:return xs[0]
        y=p.id();C.append([-y,*xs]);C.extend([[y,-x] for x in xs]);return y
    def AND(xs):return -OR([-x for x in xs])
    def am(xs,k):
        k-=xs.count(-F)
        xs=[x for x in xs if abs(x)!=F]
        if k<0:C.append([])
        elif k<len(xs):C.extend(CardEnc.atmost(xs,bound=k,vpool=p).clauses)
    def exact(xs,k):am(xs,k);am([-x for x in xs],len(xs)-k)
    ex={}
    for v in range(4,25):
        ex[v]=[p.id() for _ in range(5)]
        ys=[X[ab(v,u)] for u in V if u!=v]+[-x for x in ex[v]]
        exact(ys,12)
        C.extend([[-b,a] for a,b in zip(ex[v],ex[v][1:])])
    exact([d for xs in ex.values() for d in xs],5)
    for sz,sign in [(5,1),(6,-1)]:
        for q in combinations(V,sz):
            ls=[sign*X[k] for k in combinations(q,2)]
            if -F not in ls:C.append([x for x in ls if x!=F])
    sides=[]
    for a,b in combinations(range(4),2):
        vs=tuple(v for v in V if v not in (a,b) and X[ab(a,v)]==F and X[ab(b,v)]==F)
        sides.append(vs)
        for v in vs:am([-X[ab(v,u)] for u in vs if u!=v],5)
        am([X[k] for k in combinations(vs,2)],4*len(vs)-10)
    # Symmetry breaking on interchangeable singleton/multiple mask labels.
    # This is an unordered graph symmetry, not an ordering constraint.
    for a in range(4,24):
        b=a+1
        if M[a]!=M[b]:continue
        eq=-F
        for v in V:
            if v in (a,b):continue
            u,w=X[ab(a,v)],X[ab(b,v)]
            if u!=w:
                C.append([-eq,-u,w])
                eq=AND([eq,OR([-u,w]),OR([u,-w])])
    stats={}
    for v in range(4,25):
        if M[v].bit_count()!=1:continue
        i=M[v].bit_length()-1
        others=[w for w in range(4,25) if w!=v and ab(v,w) not in facts]
        fixed={w for w in V if w!=v and X[ab(v,w)]==-F}
        xs=[B[ab(v,w)] for w in others]
        allowed=[]
        counts=Counter()
        for choose in combinations(range(len(others)),7-len(fixed)):
            nb=fixed|{others[j] for j in choose}
            if any(v in s and sum(u not in nb for u in s if u!=v)>5 for s in sides):continue
            # The removed root becomes a singleton of bit i.
            seq=(1<<i,)+tuple((M[w]&~(1<<i))|((1<<i) if w in nb else 0)
                              for w in range(4,25) if w!=v)
            nt=H.get(hist(seq),-1)
            if nt<t:continue
            # A swapped root is a legitimate eligible root. The supplied
            # elimination of 12-sides can instead be checked directly here
            # by leaving them IN. Only the minimum-index test is used.
            counts[nt]+=1
            allowed.append(sum(1<<j for j in choose))
        if M[v] not in stats:stats[M[v]]=dict(sorted(counts.items()))
        cons={}
        def trie(j,ls):
            if not ls:return F
            if j==len(xs):return -F
            lo=trie(j+1,[u for u in ls if not(u>>j&1)])
            hi=trie(j+1,[u for u in ls if u>>j&1])
            if lo==hi:return lo
            k=(j,lo,hi)
            if k not in cons:
                z=p.id();x=xs[j]
                # Only the forward implication is necessary for acceptance.
                C.extend([[-z,x,lo],[-z,-x,hi]])
                cons[k]=z
            return cons[k]
        a=trie(0,allowed)
        C.append([ex[v][0],a])
    return C,B,stats,facts

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b

def slot_order(blue,budget):
    N=[0]*25
    for a,b in blue:N[a]|=1<<b;N[b]|=1<<a
    allv=(1<<25)-1;q=[];before=[0]*25;outer=[0]*25
    nodes=0
    def dfs(P,seen,dead,covered):
        nonlocal nodes
        nodes+=1
        if nodes>budget:return None
        if P==allv:return tuple(q)
        j=len(q)+1;rem=allv^P
        options=rem if j==1 else rem&(N[q[0]] if j==2 else covered)
        for v in bits(options):
            bit=1<<v;rest=rem^bit;hits=N[v]&P;ds=hits&dead
            if ds.bit_count()!=int(j>=5) or (ds and before[ds.bit_length()-1]&hits):continue
            sh=hits&seen
            if bool(sh)!=(j>=3):continue
            killed=0
            if sh:
                s=next(x for x in reversed(q) if sh>>x&1)
                if dead>>s&1:continue
                killed=hits&before[s]&~dead
                if killed&~seen or any(outer[b]&rest for b in bits(killed)):continue
            nd=dead|killed;ns=seen|hits
            if (N[v]&rest).bit_count()<int(j<=24)+int(j<=22):continue
            if any((N[b]&rest).bit_count()<int(i<24 and not(ns>>b&1))+int(i<22 and not(nd>>b&1))
                   for i,b in enumerate(q)):continue
            before[v]=P;outer[v]=N[v]&covered&rest
            q.append(v);r=dfs(P|bit,ns,nd,covered|N[v]);q.pop()
            if r is not False:return r
        return False
    return dfs(0,0,0,0),nodes

def checked(C,limit):
    with Glucose4(bootstrap_with=C,with_proof=True) as ss:
        ss.conf_budget(limit)
        if ss.solve_limited() is not False:return None
        raw=ss.get_proof() or []
    digest=sha256();cnt=0
    with Glucose4(bootstrap_with=C) as ck:
        for line in raw:
            if line.startswith('d'):continue
            ls=list(map(int,line.split()));assert ls.pop()==0
            assert not ck.propagate(assumptions=[-x for x in ls])[0]
            ck.add_clause(ls);cnt+=1;digest.update((line+'\n').encode())
        assert not ck.propagate()[0]
    return cnt,digest.hexdigest()

for t in (15,14,11,9,8,7,4,3):
    since=monotonic()
    C,B,stats,facts=build(t)
    print('minimum',t,'per-singleton admissible regular rows by swapped type',stats,flush=True)
    tested=Counter()
    # Stronger minimum constraints first. No canonical claim for any
    # limited result; checked UNSAT with no blocking cuts excludes t.
    with Cadical195(bootstrap_with=C) as sol:
        for _ in range(20):
            sol.conf_budget(180000 if not tested else 30000)
            r=sol.solve_limited()
            if r is None:
                tested['generator budget']+=1
            elif r is False:
                print('minimum',t,'generator UNSAT','no-block RUP',checked(C,220000) if
                      not (tested['order rejected']+tested['order timeout']) else 'not asserted',flush=True)
                break
            else:
                M=set(sol.get_model())
                blue={ij for ij,x in B.items() if x in M}
                assert len(blue)==90
                q,n=slot_order(blue,40000)
                mask=sum(1<<index[ij] for ij in blue)
                if q is False:tested['order rejected']+=1
                elif q is None:tested['order timeout']+=1
                else:
                    red={ij for ij in pairs if ab(q[ij[0]],q[ij[1]]) not in blue}
                    K=sum(all(ij in red for ij in combinations(s,2)) for s in combinations(V,5))
                    A=sum(not red.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
                          for a,b,c,d,e,f in combinations(V,6))
                    assert len(red)==210 and K==A==0
                    print('VERIFIED',t,hex(sum(1<<index[ij] for ij in red)),K,A,flush=True)
                    raise SystemExit
                if sum(tested[x] for x in ['order rejected','order timeout'])==1:
                    print('first abstract blue mask',t,hex(mask),'order status',q,'DFS nodes',n,flush=True)
                sol.add_clause([-B[ij] for ij in sorted(blue) if ij not in facts])
            if monotonic()-since>23 or monotonic()-start>257:break
    print('minimum',t,'results',dict(tested),'elapsed',round(monotonic()-start,1),flush=True)
    if monotonic()-start>257:break
```
