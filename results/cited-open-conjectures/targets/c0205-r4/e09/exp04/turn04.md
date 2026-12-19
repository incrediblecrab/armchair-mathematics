```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import comb, factorial, prod, perm
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Independent coverage audit: generate component types from binary matrices,
# not a tree-isomorphism library. Rows are Q; bits in a row are P.
n=14
V=range(n)
typ=[(1,0,(),1),(0,1,(0,),1)]
for a in range(1,5):
    for b in range(1,5):
        orbits=Counter()
        for es in combinations(range(a*b),a+b-1):
            rows=[0]*b
            for z in es: rows[z//a]|=1<<(z%a)
            cols=[sum(r>>j&1 for r in rows) for j in range(a)]
            if 0 in rows or 0 in cols: continue
            if a+b+sum(r.bit_count()==1 for r in rows)+cols.count(1)>10: continue
            reach=1
            while True:
                nxt=reach
                for r in rows:
                    if r&reach: nxt|=r
                if nxt==reach: break
                reach=nxt
            if reach!=(1<<a)-1: continue
            canon=min(tuple(sorted(sum(((r>>j)&1)<<pi[j] for j in range(a)) for r in rows))
                      for pi in permutations(range(a)))
            orbits[canon]+=1
        for rows,orb in sorted(orbits.items()):
            assert factorial(a)*factorial(b)%orb==0
            typ.append((a,b,rows,factorial(a)*factorial(b)//orb))
profiles=[(p,14-p,l,h) for p in (7,6) for l in range(3,13-(14-p))
          for h in range(14-p+l,13)]
def forest(p,q,c):
    def rec(j,a,b,k,L):
        if not k:
            if a==b==0: yield L
            return
        if not k<=a+b<=8*k or max(a,b)>4*k: return
        for i in range(j,len(typ)):
            x,y,*_=typ[i]
            if x<=a and y<=b: yield from rec(i,a-x,b-y,k-1,L+(i,))
    for L in rec(0,p,q,c,()):
        den=prod(typ[i][3] for i in L)*prod(factorial(k) for k in Counter(L).values())
        w,rem=divmod(factorial(p)*factorial(q),den); assert rem==0
        H=[]; s=0; t=p
        for i in L:
            a,b,rows,_=typ[i]
            H.extend((t+j,s+k) for j,r in enumerate(rows) for k in range(a) if r>>k&1)
            s+=a; t+=b
        yield L,w,tuple(H)
allowed=Counter()
for a,b,_,aut in typ: allowed[a,b]+=factorial(a)*factorial(b)//aut
@lru_cache(None)
def labeled(p,q,c,filt):
    if p==0: return int(q==c)
    if c<=0: return 0
    z=0
    for a in range(1,p+1):
        for b in range(q+1):
            T=allowed[a,b] if filt else (a**(b-1)*b**(a-1) if b else int(a==1))
            if T: z+=comb(p-1,a-1)*comb(q,b)*T*labeled(p-a,q-b,c-1,filt)
    return z

def partitions(k):
    seq=[0]
    def rec():
        if len(seq)==k:
            yield tuple(seq); return
        for a in range(2+max(seq)):
            seq.append(a); yield from rec(); seq.pop()
    yield from rec()
def light(p,q,l):
    z=0
    for x in partitions(l):
        for y in partitions(l):
            if len(set(zip(x,y)))<l: continue
            if not any(len({x[i] for i in t})==len({y[i] for i in t})==3
                       for t in combinations(range(l),3)): continue
            z+=perm(p,1+max(x))*perm(q,1+max(y))
    assert z%factorial(l)==0
    return z//factorial(l)

def pm(p,q,H):
    if p!=q: return False
    m={}
    def aug(t,seen):
        for u,v in H:
            if u!=t or v in seen: continue
            seen.add(v)
            if v not in m or aug(m[v],seen):
                m[v]=u; return True
        return False
    return all(aug(t,set()) for t in range(p,14))

work=[]
print("profile : all labeled heavy forests / after component bound / representatives / eligible labeled light supports")
for profile in profiles:
    p,q,l,h=profile
    F=list(forest(p,q,14-h)); w=sum(t[1] for t in F)
    assert w==labeled(p,q,14-h,True)
    print(profile,labeled(p,q,14-h,False),w,len(F),light(p,q,l))
    if profile==(7,7,3,10):
        W=[t for t in F if pm(p,q,t[2])]
        print("PM post-component: reps / labeled heavy forests / per reserved matching",
              len(W),sum(t[1] for t in W),sum(t[1] for t in W)//factorial(7))
    work.extend((profile,L,w,H) for L,w,H in F)

# Independent SAT benchmark without *any* leaf, size-packing or cut-domain
# pruning. Only incidence, degrees, witnesses, Lemma 2.1 and connectivity.
def raw(p,q,l,H):
    pool=IDPool(); C=[]
    def cap(xs,b):
        if b<0: C.append([])
        elif b==0: C.extend([[-i] for i in xs])
        elif b<len(xs): C.extend(CardEnc.atmost(xs,b,vpool=pool).clauses)
    def interval(xs,lb,ub):
        cap(xs,ub); cap([-i for i in xs],len(xs)-lb)
    A={(u,v):pool.id() for u in V for v in V if u!=v and (u<p or v>=p or (u,v) in H)}
    C.extend([[A[e]] for e in H])
    for u in V:
        ins=[a for (v,w),a in A.items() if w==u]
        outs=[a for (v,w),a in A.items() if v==u]
        if u<p:
            interval(outs,3,3); interval(ins,4,4+len(H)-l-p)
        else:
            interval(ins,3,3); interval(outs,4,4+len(H)-l-q)
    L={e:a for e,a in A.items() if e[0]<p<=e[1]}
    interval(list(L.values()),l,l)
    for v in V: cap([a for e,a in L.items() if v in e],l-2)
    for z in combinations(V,2): C.append([a for e,a in L.items() if not set(z).intersection(e)])
    B={}; D={}
    for e in H:
        u,v=e
        B[e]=[pool.id() for j in V]; D[e]=[pool.id() for j in V]
        sep=[pool.id() for j in V]
        for x,y,s in zip(B[e],D[e],sep): C.extend([[x,y,s],[-x,-y],[-x,-s],[-y,-s]])
        interval(sep,2,2); C.extend([[B[e][u]],[D[e][v]]])
        for (i,j),a in A.items():
            if (i,j)!=e: C.append([-B[e][i],-D[e][j],-a])
    for e,f in combinations(H,2):
        if e[1]==f[1]: C.extend([[-x,-y] for x,y in zip(B[e],B[f])])
        if e[0]==f[0]: C.extend([[-x,-y] for x,y in zip(D[e],D[f])])
    return C,A
def checkmodel(A,pos,H):
    E={e for e,a in A.items() if a in pos}
    bad=set(); cert={}; checks=0
    for k in range(3):
        for S in combinations(V,k):
            R=set(V)-set(S); checks+=1
            def reach(u,skip):
                X={u}; todo=[u]
                while todo:
                    t=todo.pop()
                    for v in R-X:
                        if (t,v) in E and (t,v)!=skip: X.add(v); todo.append(v)
                return X
            for u in R:
                X=reach(u,None)
                if X!=R:
                    bad.add(tuple(a for (i,j),a in A.items() if i in X and j in R-X))
                    break
            else:
                if k==2:
                    for e in H:
                        if e in cert or not set(e)<=R: continue
                        X=reach(e[0],e)
                        if e[1] not in X:
                            assert {f for f in E if f[0] in X and f[1] in R-X}=={e}
                            cert[e]=(sorted(X),S,sorted(R-X))
    if not bad:
        assert len(cert)==len(H) and checks==106
        print("CANDIDATE",sorted(E),checks,cert,flush=True)
    return bad
def trial(profile,H,budget):
    C,A=raw(*profile[:3],H); added=0
    with Solver(name='g4',bootstrap_with=C) as s:
        for i in range(10):
            s.conf_budget(budget); ans=s.solve_limited()
            if ans is not True: return ('unknown' if ans is None else 'UNSAT'),added
            bad=checkmodel(A,set(s.get_model()),H)
            if not bad: return 'SAT',added
            for z in sorted(bad): s.add_clause(z)
            added+=len(bad)
        return 'unknown',added

start=monotonic(); stats=Counter()
# Deterministic disjoint strata, perfect-matching cores first.
work.sort(key=lambda t:(not (t[0]==(7,7,3,10) and pm(7,7,t[3])),
                        sha256(repr((t[0],t[1])).encode()).digest()))
for j,(profile,L,w,H) in enumerate(work):
    ans,added=trial(profile,H,1000)
    stats[profile,ans]+=1
    if j<5: print("PM raw",L,"contracted weight",w//factorial(7),ans,"added",added,flush=True)
    if ans=='SAT' or monotonic()-start>205: break
print("Raw independent solver, budgeted; unknown is not UNSAT:",dict(sorted(stats.items())),
      "processed",j+1,"seconds",round(monotonic()-start,1),flush=True)
```
