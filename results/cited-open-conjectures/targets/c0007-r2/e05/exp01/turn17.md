```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

# Full-slot branch. Transfer the supplied rooted 12-side exclusion to
# EVERY regular red pair. Such a pair with 12 common red neighbours has
# at least seven regular vertices in that side (only five deficit units).
# Two of the seven must be red-adjacent, since a blue K6 is forbidden.
# They extend the pair to an eligible root exhibiting the excluded side.
# Thus every regular red pair has <=11 common red, equivalently <=2
# common BLUE neighbours. The extension argument does not apply to pairs
# with an irregular endpoint, so do not impose the cap on those pairs.
start=monotonic()
V=tuple(range(25))
pairs=tuple(combinations(V,2))
pr=tuple(combinations(range(4),2))
def ab(a,b):return (a,b) if a<b else (b,a)
perms=list(permutations(range(4)))
maps=[[sum(1<<q[i] for i in range(4) if m>>i&1) for m in range(16)] for q in perms]
T=[]
for sizes in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
    sing=tuple(1<<i for i in range(4) for _ in range(sizes[i]))
    heavy=[m for m in range(1,16) if m.bit_count()>1];S=set()
    for h in combinations_with_replacement(heavy,21-len(sing)):
        if all(sum(m>>i&1 for m in h)==7-sizes[i] for i in range(4)):
            S.add(min(tuple(sorted(z[x] for x in sing+h)) for z in maps))
    T.extend(sorted(S))
def weights(seq):
    return tuple(sum((m>>i&1)*(m>>j&1) for m in seq) for i,j in pr)
good=[i for i,s in enumerate(T) if max(weights(s))<=2]
print('all root templates with no 12-side',good,flush=True)
catalog={tuple(sorted(z[m] for m in T[i])):i for i in good for z in maps}

def build(t):
    M=(0,)*4+T[t];p=IDPool()
    B={e:p.id() for e in pairs};F=p.id();C=[[-F]]
    def add(*xs):
        if -F not in xs:C.append([x for x in xs if x!=F])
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
        k-=xs.count(-F);xs=[x for x in xs if abs(x)!=F]
        if k<0:C.append([])
        elif k<len(xs):C.extend(CardEnc.atmost(xs,bound=k,vpool=p).clauses)
    def exact(xs,k):am(xs,k);am([-x for x in xs],len(xs)-k)
    def th(xs,k):
        h=[-F]+[F]*k
        for x in xs:
            if x!=F:h=[-F]+[OR([h[i],AND([x,h[i-1]])]) for i in range(1,k+1)]
        return h
    def allow(xs,rows):
        memo={}
        def rec(j,ls):
            if not ls:return F
            if j==len(xs):return -F
            a=rec(j+1,[u for u in ls if not u>>j&1])
            b=rec(j+1,[u for u in ls if u>>j&1])
            if a==b:return a
            k=(j,a,b)
            if k not in memo:
                z=p.id();add(-z,xs[j],a);add(-z,-xs[j],b);memo[k]=z
            return memo[k]
        return rec(0,rows)
    X={}
    for (a,b),x in B.items():
        fixed=None
        if a<4:fixed=b>=4 and bool(M[b]>>a&1)
        elif M[a]==M[b] and M[a].bit_count()==1:fixed=True
        X[a,b]=x if fixed is None else (-F if fixed else F)
        if fixed is not None:add(x if fixed else -x)
    extra=[[F]*5 for _ in range(4)]+[[p.id() for _ in range(5)] for _ in range(21)]
    ir=[z[0] for z in extra]
    for v in range(4,25):
        exact([X[ab(v,u)] for u in V if u!=v]+[-x for x in extra[v]],12)
        for a,b in zip(extra[v],extra[v][1:]):add(-b,a)
    exact(sum(extra[4:],[]),5)
    for sz,sgn in [(5,1),(6,-1)]:
        for q in combinations(V,sz):add(*(sgn*X[e] for e in combinations(q,2)))
    for a in range(4,24):
        b=a+1
        if M[a]!=M[b]:continue
        eq=-F
        for x,y in list(zip(extra[a],extra[b]))+[(X[ab(a,v)],X[ab(b,v)]) for v in V if v not in (a,b)]:
            if x!=y:add(-eq,-x,y);eq=AND([eq,OR([-x,y]),OR([x,-y])])
    sides=[]
    for a,b in pr:
        side=tuple(v for v in V if v not in (a,b) and X[ab(v,a)]==X[ab(v,b)]==F)
        sides.append(side)
        for v in side:am([-X[ab(u,v)] for u in side if u!=v],5)
        am([X[e] for e in combinations(side,2)],4*len(side)-10)
    W={}
    for (a,b),x in X.items():
        if x==-F:continue
        h=th([AND([X[ab(v,a)],X[ab(v,b)]]) for v in V if v not in (a,b)],3)
        add(x,ir[a],ir[b],-h[3])
        W[a,b]=[AND([h[i],-h[i+1]]) for i in range(3)]

    # Pair weights alone have few signatures. At each eligible K4 with
    # >=2 original roots require its six weights to match one allowed
    # oriented template. In addition every eligible red triangle face has
    # a permitted three-weight projection, even if it shares no named root.
    pats=sorted({weights(tuple(z[m] for m in T[i])) for i in good if i>=t for z in maps})
    tri_pat=sorted({(w[0],w[1],w[3]) for w in pats})
    face={}
    for q in combinations(V,3):
        es=tuple(combinations(q,2))
        if any(e not in W for e in es):continue
        g=p.id();face[q]=g
        add(-g,OR([AND([W[e][k] for e,k in zip(es,z)]) for z in tri_pat]))
        if q[0]<4:
            rr=[AND([-X[ab(v,u)] for u in q]) for v in V if v not in q]
            l=len(C);am(rr,5)
            for c in C[l:]:c.extend(X[e] for e in es if X[e]!=F)
    for q in combinations(V,4):
        es=tuple(combinations(q,2))
        if any(e not in W for e in es):continue
        active=AND([-X[e] for e in es]+[-ir[v] for v in q])
        for z in combinations(q,3):add(-active,face[z])
        if q[1]<4:
            add(-active,OR([AND([W[e][k] for e,k in zip(es,z)]) for z in pats]))

    # A regular vertex with a red edge to root j can hit at most two
    # members of that root's entire blue neighbourhood. Enumerating this
    # BEFORE encoding each row also filters regular heavy-mask rows.
    for v in range(4,25):
        fixed={w for w in V if w!=v and X[ab(v,w)]==-F}
        oth=[w for w in V if w!=v and abs(X[ab(v,w)])!=F]
        rows=[]
        for jj in combinations(range(len(oth)),7-len(fixed)):
            nb=fixed|{oth[j] for j in jj}
            if any(sum(u>=4 and bool(M[u]>>j&1) for u in nb)>2
                   for j in range(4) if not M[v]>>j&1):continue
            if any(v in s and sum(u not in nb for u in s if u!=v)>5 for s in sides):continue
            bit=M[v]
            if bit.bit_count()==1:
                s=tuple(sorted([bit]+[(M[w]&~bit)|(bit if w in nb else 0)
                                     for w in range(4,25) if w!=v]))
                if catalog.get(s,-1)<t:continue
            rows.append(sum(1<<j for j in jj))
        add(ir[v],allow([X[ab(v,w)] for w in oth],rows))
    return C,B,th(ir[4:],6),th([ir[v] for v in range(4,25) if M[v].bit_count()>1],6)

for t in (3,9,8,7,4):
    if monotonic()-start>242:break
    C,B,h,g=build(t)
    keys=[(k,d) for k in ([5] if t==3 else [2,3,4,5]) for d in range(k+1)]
    units={(k,d):[h[k],-h[k+1],g[d],-g[d+1]] for k,d in keys}
    before=monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as ss, Minisat22(bootstrap_with=C) as ck:
        stat=Counter()
        for lim in (1500,8000,40000):
            for key in keys:
                if not ss.propagate(assumptions=units[key])[0]:continue
                ss.conf_budget(lim);r=ss.solve_limited(assumptions=units[key]);stat[str(r)]+=1
                if r:
                    m=set(ss.get_model());R={e for e,x in B.items() if x not in m}
                    K=sum(all(e in R for e in combinations(q,2)) for q in combinations(V,5))
                    A=sum(not R.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
                          for a,b,c,d,e,f in combinations(V,6))
                    mask=sum(1<<i for i,e in enumerate(pairs) if e in R)
                    print('unordered only',t,key,hex(mask),'label-order K5/AP6',K,A,flush=True)
                    assert len(R)==210 and K==0
                    if not A:raise SystemExit
                if monotonic()-before>16:break
            if monotonic()-before>16:break
        digest=sha256();cnt=0;left=keys[:]
        for line in ss.get_proof() or []:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:continue
            ck.add_clause(c);cnt+=1;digest.update((' '.join(map(str,c))+' 0\n').encode())
            if cnt%500==0:
                left=[key for key in left if ck.propagate(assumptions=units[key])[0]]
                if not left or monotonic()-before>38:break
        left=[key for key in left if ck.propagate(assumptions=units[key])[0]]
        print('210 minimum',t,'checked UNSAT (irregular,total heavy irregular)',
              sorted(set(keys)-set(left)),'unclosed',left,'global RUP',cnt,digest.hexdigest(),
              'solver',dict(stat),'elapsed',round(monotonic()-start,1),flush=True)
```
