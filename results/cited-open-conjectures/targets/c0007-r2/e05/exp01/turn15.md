```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

# Finish the two outstanding five-irregular branches at 210.
# Here every blue degree is 7 or 8. Enumerate regular singleton rows,
# imposing the minimum-root test on a swap. In addition, for every
# regular red K4, every outsider hits at most two of its vertices in
# blue: all templates at or above minimum 11 have only singles/doubles.
# Use no catalogue or previous 12-side exclusion.
start=monotonic()
V=tuple(range(25))
pairs=tuple(combinations(V,2))
def ab(a,b):return (a,b) if a<b else (b,a)
perms=list(permutations(range(4)))
maps=[[sum(1<<q[i] for i in range(4) if m>>i&1) for m in range(16)] for q in perms]
T=[]
for sizes in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
    singles=tuple(1<<i for i in range(4) for _ in range(sizes[i]))
    heavy=[m for m in range(1,16) if m.bit_count()>1]
    orb=set()
    for h in combinations_with_replacement(heavy,21-len(singles)):
        if all(sum(m>>i&1 for m in h)==7-sizes[i] for i in range(4)):
            orb.add(min(tuple(sorted(z[x] for x in singles+h)) for z in maps))
    T.extend(sorted(orb))
catalog={tuple(sorted(z[m] for m in s)):t for t,s in enumerate(T) for z in maps}
assert len(T)==18 and max(m.bit_count() for s in T[11:] for m in s)==2

def build(t):
    M=(0,)*4+T[t]
    p=IDPool()
    B={e:p.id() for e in pairs}
    F=p.id()
    C=[[-F]]
    def add(*c):
        if -F not in c:C.append([x for x in c if x!=F])
    cache={}
    def OR(xs):
        xs=tuple(sorted(set(x for x in xs if x!=F)))
        if not xs:return F
        if -F in xs:return -F
        if len(xs)==1:return xs[0]
        if xs not in cache:
            z=p.id()
            C.append([-z,*xs]);C.extend([[z,-x] for x in xs]);cache[xs]=z
        return cache[xs]
    def AND(xs):return -OR([-x for x in xs])
    def am(xs,k):
        k-=xs.count(-F)
        xs=[x for x in xs if abs(x)!=F]
        if k<0:C.append([])
        elif k<len(xs):C.extend(CardEnc.atmost(xs,bound=k,vpool=p).clauses)
    def exact(xs,k):am(xs,k);am([-x for x in xs],len(xs)-k)
    X={}
    for (a,b),z in B.items():
        fixed=None
        if a<4:fixed=b>=4 and bool(M[b]>>a&1)
        elif M[a]==M[b] and M[a].bit_count()==1:fixed=True
        X[a,b]=z if fixed is None else (-F if fixed else F)
        if fixed is not None:add(z if fixed else -z)
    ir=[F]*4+[p.id() for _ in range(21)]
    exact(ir[4:],5)
    for v in range(4,25):
        exact([X[ab(v,u)] for u in V if u!=v]+[-ir[v]],8)
    for sz,sgn in [(5,1),(6,-1)]:
        for q in combinations(V,sz):add(*(sgn*X[e] for e in combinations(q,2)))
    sides=[]
    for a,b in combinations(range(4),2):
        vs=tuple(v for v in V if v not in (a,b) and X[ab(a,v)]==X[ab(b,v)]==F)
        sides.append(vs)
        for v in vs:am([-X[ab(v,u)] for u in vs if u!=v],5)
        am([X[e] for e in combinations(vs,2)],4*len(vs)-10)
    for a in range(4,24):
        b=a+1
        if M[a]!=M[b]:continue
        eq=-F
        for x,y in [(ir[a],ir[b])]+[(X[ab(a,v)],X[ab(b,v)]) for v in V if v not in (a,b)]:
            if x!=y:
                add(-eq,-x,y);eq=AND([eq,OR([-x,y]),OR([x,-y])])
    # Exact row table on regular singletons. For irregular singletons
    # keep the independent red-degree caps on all sides, but no swap.
    for v in range(4,25):
        if M[v].bit_count()!=1:continue
        i=M[v].bit_length()-1
        fixed={w for w in V if w!=v and X[ab(v,w)]==-F}
        oth=[w for w in V if w!=v and abs(X[ab(v,w)])!=F]
        xs=[X[ab(v,w)] for w in oth]
        ls=[]
        for jj in combinations(range(len(oth)),7-len(fixed)):
            nb=fixed|{oth[j] for j in jj}
            if any(v in s and sum(u not in nb for u in s if u!=v)>5 for s in sides):continue
            seq=tuple(sorted([1<<i]+[(M[w]&~(1<<i))|((1<<i) if w in nb else 0)
                                      for w in range(4,25) if w!=v]))
            if catalog.get(seq,-1)>=t:ls.append(sum(1<<j for j in jj))
        memo={}
        def trie(j,ls):
            if not ls:return F
            if j==len(xs):return -F
            a=trie(j+1,[u for u in ls if not u>>j&1])
            b=trie(j+1,[u for u in ls if u>>j&1])
            if a==b:return a
            k=(j,a,b)
            if k not in memo:
                z=p.id();add(-z,xs[j],a);add(-z,-xs[j],b);memo[k]=z
            return memo[k]
        add(ir[v],trie(0,ls))
    # A red triangle on a regular K4 face has no common blue vertex.
    # Cache the obstruction once per triangle, not once per K4.
    face={}
    for q in combinations(V,3):
        if any(X[e]==-F for e in combinations(q,2)):continue
        triples=[AND([X[ab(v,u)] for u in q]) for v in V if v not in q]
        face[q]=OR(triples)
    for q in combinations(V,4):
        es=tuple(combinations(q,2))
        if any(X[e]==-F for e in es):continue
        bad=OR([face[s] for s in combinations(q,3)])
        add(-bad,*[ir[v] for v in q],*[X[e] for e in es])
    # If two vertices form a red pair, their red common side is
    # triangle-free. For *every* red triangle its common red neighbours
    # are a blue clique, hence there are at most five of them. Specialize
    # here to triangles with a named root to keep the counters small.
    for q in combinations(V,3):
        if q[0]>=4 or q not in face:continue
        nb=[AND([-X[ab(v,u)] for u in q]) for v in V if v not in q]
        before=len(C);am(nb,5)
        for c in C[before:]:c.extend(X[e] for e in combinations(q,2) if X[e]!=F)
    # Exhaustive secondary partition by how many of the 5 irregulars
    # have a double mask. Disjoint exact thresholds, usable as proof units.
    h=[-F]+[F]*6
    for v in range(4,25):
        if M[v].bit_count()==2:
            h=[-F]+[OR([h[k],AND([ir[v],h[k-1]])]) for k in range(1,7)]
    return C,B,h

def experiment(t,seconds):
    C,B,h=build(t)
    print('full 210, minimum',t,'five-irregular CNF clauses',len(C),flush=True)
    since=monotonic()
    keys=list(range(6))
    units={k:[h[k],-h[k+1]] for k in keys}
    # Proof-generating solver may learn across cubes. Nothing is imported
    # into the other solver unless it passes RUP with NO cube assumptions.
    with Glucose4(bootstrap_with=C,with_proof=True) as s, Minisat22(bootstrap_with=C) as ck:
        statuses=Counter()
        for budget in (5000,35000,120000):
            for k in keys:
                if not s.propagate(assumptions=units[k])[0]:continue
                s.conf_budget(budget)
                r=s.solve_limited(assumptions=units[k])
                statuses[str(r)]+=1
                if r:
                    pos=set(s.get_model())
                    blue={e for e,x in B.items() if x in pos}
                    red=set(pairs)-blue
                    k5=sum(all(e in red for e in combinations(q,2)) for q in combinations(V,5))
                    ap=sum(not red.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
                           for a,b,c,d,e,f in combinations(V,6))
                    mask=sum(1<<j for j,e in enumerate(pairs) if e in red)
                    print('unordered graph',t,k,hex(mask),'label-order K5/AP6',k5,ap,flush=True)
                    assert len(red)==210 and k5==0
                    if not ap:raise SystemExit
                if monotonic()-since>seconds:break
            if monotonic()-since>seconds:break
        raw=s.get_proof() or []
        digest=sha256();cnt=0;skips=0
        left=keys[:]
        for line in raw:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:
                skips+=1;continue
            ck.add_clause(c);cnt+=1
            digest.update((' '.join(map(str,c))+' 0\n').encode())
            if cnt%1000==0:
                left=[k for k in left if ck.propagate(assumptions=units[k])[0]]
                if not left or monotonic()-since>seconds+54:break
        left=[k for k in left if ck.propagate(assumptions=units[k])[0]]
        print('210 minimum',t,'five irregulars, certified UNSAT double-mask counts',
              [k for k in keys if k not in left],'unclosed',left,'global RUP additions',cnt,
              'skipped',skips,'SHA256',digest.hexdigest(),'CDCL',dict(statuses),
              'elapsed',round(monotonic()-start,1),flush=True)
for t in (15,11):experiment(t,68)
```
