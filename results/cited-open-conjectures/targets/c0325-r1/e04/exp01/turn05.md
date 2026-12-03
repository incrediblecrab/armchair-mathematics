```python
import base64, zlib, json, time, itertools
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

blob="eNptUkuuxDAIuxCLAOF3lqr3v8ZzGjJvRuoiwsLEGJLruoLE5KaLmYQpBtmYZIKjwNM2hTyrvnBNiNXbxaKJu0niTLMcFM5MsgjyudqipxoFFKD0W5Io4a2SSZXESDOUVIy00IhRBoFkR5kGTaEUlIGGF5VCGbywPb5CfauVUGFsKGrWR8UzQduAHLE5eCVdozS/rwOIw4XS9H/OZS5OMAHaghPkOcAJhYx9D+484A7SaPtynXsAmGPln4oeMb9oieNh99n+YQ779EKfAaeCY71XITP52mvwy5Opr6Xl2zOgjvV51tX9+TTrIbD2Vb+WDAdIXvgStGaGgY7aEQpPtI7eMTpmx+rI4wA+QA7QA44oH1X2bsdbFzucB5xUtUcAOUA/mXHQI3Xff2j4q9w="
rich,pairs=json.loads(zlib.decompress(base64.b64decode(blob)))
a,b,p=7,9,1<<16

def lines(n,ls):
    fl=list(ls)
    for i,j in itertools.combinations(range(n+1),2):
        m=(1<<i)|(1<<j)
        if all(m&l!=m for l in ls): fl.append(m)
    return [l for l in fl if l<1<<n],[l^(1<<n) for l in fl if l>=1<<n]

S=np.arange(1<<17,dtype=np.int32)
pc=np.fromiter((i.bit_count() for i in range(1<<17)),dtype=np.int16)
# Every restriction with >=2 points of each color necessarily has rank 3.
# With just one of a color it may still be noncollinear: include those below.
d=np.array([max(0,k*(k-1)//2+k-3) for k in range(18)],dtype=np.int16)
def trial(i,j,limit):
    A,FA=lines(a,rich[i]); B,FB=lines(b,rich[j])
    sides=[(A,b,a),(B,a,0)]
    E=A+[e<<a for e in B]
    O=[list(range(a,a+b)) for _ in A]+[list(range(a)) for _ in B]
    fl=E+[e|p for e in FA]+[(e<<a)|p for e in FB]
    valid=(pc>=3)
    # If the colored subset is contained in some potential single line,
    # do not require Melchior for it. Such a restriction is at worst a
    # near pencil in any other completion and cannot witness a violation.
    for e in fl:
        if e&p:
            valid &= ((S & ~e)!=0)
    for e,oo in zip(E,O):
        for v in oo: valid &= ((S & ~(e | (1<<v)))!=0)
    s=S[valid]; m=pc[s]
    slack=m*(m-1)//2-3
    for e in fl: slack-=d[pc[s&e]]
    K=np.array([pc[s&e] for e in E],dtype=np.int8)
    K=np.where(K>=2,K+1,0).astype(np.int8)
    sel=np.array([(s>>v)&1 for v in range(16)],dtype=np.int8)
    pool=IDPool()
    X=[[pool.id() for v in oo] for oo in O]
    clauses=[]
    def exact(ids):
        clauses.append(ids)
        clauses.extend([-x,-y] for x,y in itertools.combinations(ids,2))
    for ids in X:exact(ids)
    for z,ls,n in [(0,A,b),(len(A),B,a)]:
        for v in range(n):
            clauses.append([X[z+k][v] for k in range(len(ls))])
            for k,l in itertools.combinations(range(len(ls)),2):
                if ls[k]&ls[l]:clauses.append([-X[z+k][v],-X[z+l][v]])
    for k,e in enumerate(A):
        for l,f in enumerate(B):
            for r in range(a):
                if e>>r&1:
                    for q in range(b):
                        if f>>q&1:clauses.append([-X[k][q],-X[len(A)+l][r]])
    # Lex-leader constraints for single-skeleton automorphisms, with both
    # the corresponding line indices and witness labels permuted.
    def perms(n,ls):
        signatures=[tuple(sorted(e.bit_count() for e in ls if e>>r&1)) for r in range(n)]
        groups=[tuple(q for q in range(n) if signatures[q]==g) for g in sorted(set(signatures))]
        def rel(e,u):return sum(1<<v for x,v in enumerate(u) if e>>x&1)
        lsset=set(ls); ans=[]
        for t in itertools.product(*(itertools.permutations(g) for g in groups)):
            u=list(range(n))+[n]
            for g,h in zip(groups,t):
                for x,y in zip(g,h):u[x]=y
            if all(rel(e,u) in lsset for e in ls):ans.append(tuple(u[:-1]))
        return sorted(ans,key=lambda u:(sum(x!=v for x,v in enumerate(u)),u))
    autos=[]
    for flip,(n,ls) in enumerate([(a,rich[i]),(b,rich[j])]):
        pp=perms(n,ls)
        autos.append(len(pp))
        for u in pp[1:33]:
            L=A if not flip else B
            pos={e:k for k,e in enumerate(L)}
            perm=[pos[sum(1<<u[r] for r in range(n) if e>>r&1)] for e in L]
            words=[]
            for k,xx in enumerate(X):
                first=k<len(A)
                for v,x in enumerate(xx):
                    if first and not flip:y=X[perm[k]][v]
                    elif not first and flip:y=X[len(A)+perm[k-len(A)]][v]
                    else:y=X[k][u[v]]
                    if x!=y:words.append((x,y))
            prev=0
            for x,y in words:
                gate=[-prev] if prev else []
                clauses.append(gate+[-x,y])
                t=pool.id()
                clauses.append(gate+[-x,-y,t]);clauses.append(gate+[x,y,t])
                prev=t
    models=cuts=0;best=None;candidate=None
    start=time.monotonic()
    with Solver(name='cadical195',bootstrap_with=clauses) as sol:
        while time.monotonic()-start<limit:
            sol.conf_budget(3000)
            z=sol.solve_limited()
            if z is None:continue
            if not z:return 'UNSAT',models,cuts,best,autos,None
            models+=1
            pos=set(q for q in sol.get_model() if q>0)
            w=[next(v for v,x in enumerate(xx) if x in pos) for xx in X]
            who=[oo[v] for oo,v in zip(O,w)]
            residual=slack.copy()
            for k,v in enumerate(who):residual-=K[k]*sel[v]
            bad=np.flatnonzero(residual<0)
            if not len(bad):
                candidate=([E[k]|(1<<v) for k,v in enumerate(who)]+[p|e for e in FA]+[p|(e<<a) for e in FB])
                return 'all-Melchior cover',models,cuts,0,autos,candidate
            best=min(best,len(bad)) if best is not None else len(bad)
            pick=list(bad[np.argsort(m[bad],kind='stable')[:12]])+list(bad[np.argsort(residual[bad],kind='stable')[:8]])+list(bad[::max(1,len(bad)//12)][:12])
            for h in set(pick):
                mask=int(s[h]); charges=[(int(K[k,h]),k) for k,v in enumerate(who) if mask>>v&1 and K[k,h]]
                excess=-int(residual[h]); clause=[]
                for charge,k in sorted(charges):
                    if excess>charge:excess-=charge;continue
                    clause.extend(x for x,v in zip(X[k],O[k]) if not(mask>>v&1))
                sol.add_clause(clause);cuts+=1
    return 'budget',models,cuts,best,autos,None

ans=Counter()
last=time.monotonic()
for h,(i,j,prev) in enumerate(pairs):
    status,n,c,best,aut,cert=trial(i,j,7)
    ans[status]+=1
    print(h,(i,j),status,"models/cuts/min violated restrictions/aut orders",n,c,best,aut,flush=True)
    if cert is not None:
        print("cover flat masks, red bits 0..6, blue 7..15, p=16:",cert,flush=True)
print("totals",dict(ans),"seconds",round(time.monotonic()-last,2))
```
