```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# Reproduce the fast saturated-211 result with independently checked
# shared lemmas. Every accepted lemma must be RUP WITHOUT the branch
# assumptions. A branch is closed only by a separate unit-propagation
# check with its own hole literals. Also try the template-free relaxation.
start=monotonic()
V=range(1,26)
pairs=list(combinations(V,2))
P=IDPool()
B={ij:P.id() for ij in pairs}
F=P.id()
C=[[-F]]
def OR(*xs):
    xs=tuple(dict.fromkeys(x for x in xs if x!=F))
    if not xs:return F
    if -F in xs:return -F
    if len(xs)==1:return xs[0]
    z=P.id()
    C.append([-z,*xs])
    C.extend([[z,-x] for x in xs])
    return z
def AND(*xs):return -OR(*(-x for x in xs))
def am(xs,k):
    if len(xs)>k:C.extend(CardEnc.atmost(xs,bound=k,vpool=P).clauses)
def sweep(A,col,rev):
    out={}
    for v in V:
        line=[(i,v) for i in range(1,v)] if col else [(v,j) for j in range(v+1,26)]
        z=F
        for ij in (reversed(line) if rev else line):
            out[ij],z=z,OR(z,A[ij])
    return out
pre=[dict.fromkeys(pairs,-F)]
post=[None]*4+[dict.fromkeys(pairs,-F)]
for r in range(4):
    pre.append(sweep({ij:AND(B[ij],pre[r][ij]) for ij in pairs},r%2==0,r%2==1))
for r in reversed(range(4)):
    post[r]=sweep({ij:AND(B[ij],post[r+1][ij]) for ij in pairs},r%2==0,r%2==0)
safe={}
for ij in pairs:
    W=[AND(pre[r][ij],post[r][ij]) for r in range(5)]
    for w in W:C.append([-B[ij],-w])
    safe[ij]=AND(-B[ij],-OR(*W))
sat=P.id()
for x in safe.values():C.append([-sat,-x])
slots={}
def tree(A,w='',prior=F):
    if len(w)==4:
        C.extend([[-x] for x in A.values()])
        return
    for ch in 'OI':
        word=w+ch
        odd=w.count(ch)%2==0
        col=odd if ch=='O' else not odd
        groups={}
        for ij in A:groups.setdefault(ij[int(col)],[]).append(ij)
        T={};N={}
        for v,ls in groups.items():
            z=F
            for ij in sorted(ls,reverse=not odd):
                if z!=F:N[ij]=AND(A[ij],z)
                z=OR(z,A[ij])
            T[v]=z
        assert len(T)==25-len(word)
        slots[word]=T
        missing=[-x for x in T.values()]
        am(missing+([] if prior==F else [prior]),1)
        tree(N,word,OR(prior,*missing))
tree(B)
out={(r,v):x for r in range(1,5) for v,x in slots['O'*r].items()}
inn={(r,v):x for r in range(1,5) for v,x in slots['I'*r].items()}
def hole(T,k):return [(-x if k==kk else x) for kk,x in T.items()]
relax=len(C)
delta=[]
for i in V:
    xs=[B[ij] for ij in pairs if i in ij]
    extra=[P.id() for _ in range(5)]
    ys=xs+[-x for x in extra]
    am(ys,12);am([-y for y in ys],len(ys)-12)
    C.extend([[-b,a] for a,b in zip(extra,extra[1:])])
    delta+=extra
am(delta,5)
m211=P.id()
ix=len(C);am(delta,3)
for c in C[ix:]:c.append(-m211)
degree_end=len(C)
C.extend([[B[ab] for ab in combinations(q,2)] for q in combinations(V,5)])
base=len(C)
ss={7:'111122223444458889ace',11:'11112222344445889aacc',15:'111122223444568889acc'}
def template(s):
    M=Counter([int(h,16) for h in s]+[16,17,18,19])
    Y={(i,t):P.id() for i in V for t in M}
    for i in V:
        xs=[Y[i,t] for t in M];C.append(xs);am(xs,1)
    for t,k in M.items():
        xs=[Y[i,t] for i in V];am(xs,k);am([-x for x in xs],25-k)
    Z={(i,h):OR(*(Y[i,t] for t in M if t<16 and t>>h&1)) for i in V for h in range(4)}
    for ij,x in B.items():
        i,j=ij
        for a,b in ((i,j),(j,i)):
            for h in range(4):
                y=Y[a,16+h];z=Z[b,h]
                C.extend([[-y,-z,x],[-y,z,-x]])
        for h in range(4):C.append([-Y[i,1<<h],-Y[j,1<<h],x])
def audit(M):
    pos=set(M)
    R={ij for ij in pairs if B[ij] not in pos}
    blocked=set();ap=0
    for a,b,c,d,e,f in combinations(V,6):
        rem=R.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
        ap+=not rem
        if len(rem)==1:blocked.update(rem)
    k=sum(all(ij in R for ij in combinations(q,2)) for q in combinations(V,5))
    assert not ap and R==blocked and len(R)==211
    mask=sum(1<<j for j,ij in enumerate(pairs) if ij in R)
    print('saturated witness',hex(mask),'red K5',k,'blue AP6',ap,flush=True)
    if not k:raise SystemExit

def experiment(label,cnf,extra,timecap,budgets):
    since=monotonic()
    # Fix common hypotheses as units in the proof's original CNF.
    formula=cnf+[[sat]]+[[x] for x in extra]
    outer={k:hole(out,k) for k in out}
    inner={k:hole(inn,k) for k in inn}
    with Glucose4(bootstrap_with=formula) as ck, Glucose4(bootstrap_with=formula,with_proof=True) as s:
        rows={}
        for ko,a in outer.items():
            if ck.propagate(assumptions=a)[0]:
                rows[ko]=[ki for ki,b in inner.items() if ck.propagate(assumptions=a+b)[0]]
        order=sorted(rows,key=lambda k:(len(rows[k]),k))
        print(label,'initial UP: outer open',len(rows),'paired open',sum(map(len,rows.values())),flush=True)
        status=Counter();saw_sat=False
        for budget in budgets:
            # Small paired cubes first, then larger outer cubes. Learned
            # clauses are retained across both granularities.
            for paired in (True,False):
                for ko in order:
                    a=outer[ko]
                    if not s.propagate(assumptions=a)[0]:continue
                    targets=rows[ko] if paired else [None]
                    for ki in targets:
                        h=a+inner[ki] if paired else a
                        if not s.propagate(assumptions=h)[0]:continue
                        s.conf_budget(budget)
                        ans=s.solve_limited(assumptions=h)
                        status[str(ans)]+=1
                        if ans:
                            audit(s.get_model());saw_sat=True;break
                        if monotonic()-since>timecap:break
                    if saw_sat or monotonic()-since>timecap:break
                if saw_sat or monotonic()-since>timecap:break
            if saw_sat or monotonic()-since>timecap:break
        raw=s.get_proof() or []
        # Checking unnecessary late additions is expensive. A checked prefix
        # of the stream suffices if all outer or all surviving pair cubes UP.
        digest=sha256();accepted=skipped=0
        pending={k:list(ls) for k,ls in rows.items() if ls}
        def refresh():
            for ko in list(pending):
                a=outer[ko]
                if not ck.propagate(assumptions=a)[0]:del pending[ko];continue
                pending[ko]=[ki for ki in pending[ko] if ck.propagate(assumptions=a+inner[ki])[0]]
                if not pending[ko]:del pending[ko]
        for line in raw:
            if line.startswith('d'):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:
                skipped+=1
                continue
            ck.add_clause(c)
            digest.update((' '.join(map(str,c))+' 0\n').encode())
            accepted+=1
            if accepted%1000==0:
                refresh()
                if not pending or monotonic()-since>timecap+18:break
        refresh()
        # Stating remaining pairs positively gives an unambiguous label to
        # every checked excluded branch (complement in the 90 x 90 grid).
        print(label,'CDCL',dict(status),'accepted global RUP',accepted,'unverified skipped',skipped,
              'proof SHA256',digest.hexdigest(),'remaining outer',len(pending),
              'remaining pairs',sum(map(len,pending.values())),
              'sec',round(monotonic()-since,1),flush=True)
        if sum(map(len,pending.values()))<=80:
            print(label,'unclosed pairs',pending,flush=True)
        else:
            print(label,'unclosed outer labels',[(k,len(v)) for k,v in pending.items()],flush=True)
        return bool(pending)

# Start on the requested templates, then drop restrictions only if time permits.
for t,s0 in ss.items():
    del C[base:];template(s0)
    experiment(('saturated',211,t),C,[m211],35,[220,3000])
if monotonic()-start<180:
    left=experiment(('saturated',211,'degree only'),C[:degree_end],[m211],38,[300,3000])
    if not left and monotonic()-start<230:
        experiment(('saturated',211,'AP only'),C[:relax],[],28,[300,2000])
print('total elapsed',round(monotonic()-start,1),flush=True)
```
