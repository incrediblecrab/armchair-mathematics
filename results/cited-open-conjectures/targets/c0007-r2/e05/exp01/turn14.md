```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# In the full-slot branch, test every regular K4, not just single-root
# replacements. For a regular red pair ij let w_ij count its common BLUE
# neighbours. These six weights in any eligible root are read directly
# from its template. In particular every template of index >=10 has 14
# singletons and seven doubles. No outside vertex is blue to an entire
# face of ANY eligible root when the minimum index is >=10.
start=monotonic()
V=tuple(range(25))
pairs=tuple(combinations(V,2))
pr=tuple(combinations(range(4),2))
def ab(a,b):return (a,b) if a<b else (b,a)
perms=list(permutations(range(4)))
maps=[[sum(1<<q[i] for i in range(4) if m>>i&1) for m in range(16)] for q in perms]
T=[]
for sz in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
    sing=tuple(1<<i for i in range(4) for _ in range(sz[i]))
    heavy=[m for m in range(1,16) if m.bit_count()>1]
    orb=set()
    for h in combinations_with_replacement(heavy,21-len(sing)):
        if all(sum(m>>i&1 for m in h)==7-sz[i] for i in range(4)):
            orb.add(min(tuple(sorted(z[x] for x in sing+h)) for z in maps))
    T.extend(sorted(orb))
assert len(T)==18
def weights(seq):
    return tuple(sum(bool(m&(1<<a)) and bool(m&(1<<b)) for m in seq) for a,b in pr)

def build(t):
    p=IDPool()
    B={ab:p.id() for ab in pairs}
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
            z=p.id();C.append([-z,*xs]);C.extend([[z,-x] for x in xs]);cache[xs]=z
        return cache[xs]
    def AND(xs):return -OR([-x for x in xs])
    def am(xs,k):
        k-=xs.count(-F)
        xs=[x for x in xs if abs(x)!=F]
        if k<0:C.append([])
        elif k<len(xs):C.extend(CardEnc.atmost(xs,bound=k,vpool=p).clauses)
    def thresholds(xs,k):
        h=[-F]+[F]*k
        for x in xs:
            if x!=F:h=[-F]+[OR([h[j],AND([x,h[j-1]])]) for j in range(1,k+1)]
        return h
    ms=(0,)*4+T[t]
    X={}
    for (a,b),x in B.items():
        fixed=None
        if a<4:fixed=bool(b>=4 and ms[b]>>a&1)
        elif ms[a]==ms[b] and ms[a].bit_count()==1:fixed=True
        X[a,b]=x if fixed is None else (-F if fixed else F)
        if fixed is not None:add(x if fixed else -x)
    extra={}
    for v in V:
        if v<4:
            extra[v]=[F]*5
            continue
        xs=[X[ab(v,u)] for u in V if u!=v]
        h=thresholds(xs,13)
        add(h[7]);add(-h[13]);extra[v]=h[8:13]
    ds=[x for a in range(4,25) for x in extra[a]]
    am(ds,5);am([-x for x in ds],len(ds)-5)
    ir=thresholds([extra[v][0] for v in V],6)
    for sz,sgn in [(5,1),(6,-1)]:
        for q in combinations(V,sz):add(*(sgn*X[e] for e in combinations(q,2)))
    # Lex order of equal-mask outsiders: compare excess first, then rows.
    for a in range(4,24):
        b=a+1
        if ms[a]!=ms[b]:continue
        eq=-F
        vals=list(zip(extra[a],extra[b]))+[(X[ab(a,v)],X[ab(b,v)]) for v in V if v not in (a,b)]
        for x,y in vals:
            if x!=y:
                add(-eq,-x,y)
                eq=AND([eq,OR([-x,y]),OR([x,-y])])

    # For a regular red pair the common RED side has size 9+w.
    # At w>=4 it would have at least 13 vertices; triangle-free on that
    # side forces maximum red degree 5, contrary to its peeling floor.
    W={}
    for (a,b),x in X.items():
        if x==-F:continue
        h=thresholds([AND([X[ab(a,v)],X[ab(b,v)]]) for v in V if v not in (a,b)],4)
        add(x,extra[a][0],extra[b][0],-h[4])
        W[a,b]=[AND([h[j],-h[j+1]]) for j in range(4)]

    pats=sorted({weights(tuple(z[m] for m in seq)) for seq in T[t:] for z in maps
                 if max(weights(tuple(z[m] for m in seq)))<4})
    assert all(sum(a)==7 for a in pats)
    tri=list(combinations(V,3))
    face={q:p.id() for q in tri if all(X[e]!=-F for e in combinations(q,2))}
    for q,g in face.items():
        # If all three vertices lie on a regular red K4, no vertex can
        # be blue to all three. No "at least one regular extension" is
        # presumed: g is set only by an actual fourth regular vertex.
        for v in V:
            if v not in q:add(-g,*[-X[ab(v,u)] for u in q])
        # Each such face has 1 + singleton_count red common neighbours.
        # Minimum 15 permits only singleton sizes 3 or 4, minimum 11
        # also permits size 2. All faces have at most five.
        zs=[AND([-X[ab(v,u)] for u in q]) for v in V if v not in q]
        h=thresholds(zs,6)
        add(-g,h[4 if t>=12 else 3]);add(-g,-h[6])
    count=Counter()
    for q in combinations(V,4):
        es=tuple(combinations(q,2))
        if any(X[e]==-F for e in es):continue
        active=AND([-X[e] for e in es]+[-extra[v][0] for v in q])
        for z in combinations(q,3):add(-active,face[z])
        # In a root sharing at least two original roots, apply the full
        # vector test; elsewhere the exact seven-weight sum already
        # follows from the no-triple clauses and red K5 avoidance.
        if q[1]>=4:continue
        alt=[]
        for a in pats:
            ls=[W[e][k] for e,k in zip(es,a)]
            if F not in ls:alt.append(AND(ls))
        add(-active,OR(alt))
        count[len(alt)]+=1
    print('minimum',t,'allowed ordered weight vectors',len(pats),
          'projected-root alternative counts',dict(sorted(count.items())),
          'vars/clauses',p.top,len(C),flush=True)
    return C,B,ir

def solve(C,B,units,t,k,limit,deadline):
    form=C+[[u] for u in units]
    with Glucose4(bootstrap_with=form,with_proof=True) as s:
        s.conf_budget(limit)
        r=s.solve_limited()
        if r:
            pos=set(s.get_model())
            blue={e for e,x in B.items() if x in pos}
            assert len(blue)==90
            # This is an unordered candidate only. Check the template-label
            # order directly; don't infer that failure here excludes orders.
            rr=sum(all(e not in blue for e in combinations(q,2)) for q in combinations(V,5))
            aa=sum(all(e in blue for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in combinations(V,6))
            mask=sum(1<<i for i,e in enumerate(pairs) if e not in blue)
            assert rr==0
            print('abstract graph',t,k,hex(mask),'label-order K5/AP6',rr,aa,flush=True)
            if aa==0:raise SystemExit
        if r is not False:return r,None
        raw=s.get_proof() or []
    n=0;h=sha256()
    with Glucose4(bootstrap_with=form) as ck:
        for line in raw:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            assert not ck.propagate(assumptions=[-x for x in c])[0]
            ck.add_clause(c);n+=1;h.update((line+'\n').encode())
            if n%1000==0 and monotonic()>deadline:return False,'replay incomplete'
        assert not ck.propagate()[0]
    return False,(n,h.hexdigest())

for t in (15,11):
    C,B,ir=build(t)
    for k in range(1,6):
        if monotonic()-start>256:break
        # These disjoint branches exhaust the five units of degree deficit.
        # The running-time cap is not used as an exclusion criterion.
        r,pf=solve(C,B,[ir[k],-ir[k+1]],t,k,55000,min(start+280,monotonic()+44))
        print('210 full, minimum',t,'number of irregular vertices',k,'status',r,
              'RUP',pf,'elapsed',round(monotonic()-start,1),flush=True)
    if monotonic()-start>256:break
```
