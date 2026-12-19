```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
import random

# Test whether *exact* nonextendibility of small, concrete outsider
# subsequences gives useful blockers for a symbolic placement search.
# The same fixed-order solver is reused for every projection of a given size.
def branches():
    for a,b in [(8,9),(9,8),(9,9)]:
        d=a+b; W=[]
        for aa in combinations(range(d),a):
            z=['B']*d
            for i in aa:z[i]='A'
            f=k=0
            for c in z:
                if c=='A':f+=1
                elif f:f-=1;k+=1
            if k==min(a,b):W.append(''.join(z))
        assert len(W)==4862
        M=(1<<len(W))-1
        A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
        for t in range(11 if d==17 else 10):
            o=list(range(d-t,d))+list(range(d-t))
            e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in o] for i in o]
            L=R=[[M]*d for i in o]
            for h in range(2,11):
                l=[[0]*d for _ in o];r=[[0]*d for _ in o]
                for s in range(h-1,d):
                    for i in range(d-s):
                        j=i+s
                        l[i][j]=l[i][j-1]|(e[i][j]&R[i+1][j])
                        r[i][j]=r[i+1][j]|(e[i][j]&L[i][j-1])
                L,R=l,r
            v=M
            for i in range(d):v&=~(L[i][-1]|R[0][i])
            while v:
                x=v&-v;v-=x;w=W[x.bit_length()-1]
                if d!=18 or t!=9 or w<=w[::-1].translate(str.maketrans('AB','BA')):yield w,t

S={}
def base(n):
    if n in S:return S[n]
    s=Glucose4();var=0;E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        var+=1;E[i][j]=E[j][i]=var
    for i,j,k,l in combinations(range(n),4):
        s.add_clause([-E[i][j],-E[j][k],-E[k][l],-E[i][l]])
    L=R=None
    for h in range(2,11):
        l={};r={}
        for span in range(h-1,n):
            for i in range(n-span):
                j=i+span
                for D,P,prev,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
                    cl=[E[i][j]]
                    if h>2:cl.append(-P[inner])
                    if h<10:
                        var+=1;D[i,j]=var;cl.append(var)
                        if prev in D:s.add_clause([-D[prev],var])
                    s.add_clause(cl)
        L,R=l,r
    S[n]=s,E
    return s,E

def oracle(w,t):
    d=len(w);k=d+1;cache={};calls=Counter()
    def test(ts):
        ts=tuple(ts)
        if ts in cache:return cache[ts]
        n=k+len(ts);seq=[]
        for g in range(k+1):
            seq.extend(k+i for i,x in enumerate(ts) if x//2==g)
            if g<k:seq.append(g)
        pos=[seq.index(i) for i in range(n)]
        s,E=base(n);ass=[]
        for i,j in combinations(range(n),2):
            x,y=sorted((seq[i],seq[j]))
            if t in (x,y):sign=1 if y<k else -1
            elif y<k:
                a,b=sorted(((x-t-1)%k,(y-t-1)%k))
                sign=0 if w[a]=='A' and w[b]=='B' else -1
            elif x<k:
                earlier=(pos[x]-pos[t])%n<(pos[y]-pos[t])%n
                sign=0 if earlier==(ts[y-k]%2==0) else -1
            else:sign=0
            if sign:ass.append(sign*E[i][j])
        s.conf_budget(3000)
        ans=s.solve_limited(assumptions=ass)
        calls[ans]+=1
        if ans is not None:cache[ts]=ans
        if ans is True and n==31:
            model=set(s.get_model())
            blue=[(i,j) for i,j in combinations(range(31),2) if E[i][j] in model]
            print('SAT candidate, physical blue edge list',blue,flush=True)
            raise SystemExit
        return ans
    return test,calls

def experiment(w,t,seconds):
    deadline=monotonic()+seconds
    m=30-len(w);test,calls=oracle(w,t);cap={}
    for x in range(2*(len(w)+2)):
        lim=min(m,10-t) if len(w)==17 and x//2<=t else m
        if not lim or test([x]) is False:continue
        lo=1;hi=lim+1
        while hi-lo>1:
            h=(lo+hi)//2
            if test([x]*h) is False:hi=h
            else:lo=h
        cap[x]=lo
    # Master variables are thresholds for multiplicities. A failed
    # projection with at most one direction per gap blocks all its
    # supermultisets, independent of the order in equal gaps.
    v={};top=0;f=[]
    for x,c in cap.items():
        for j in range(1,c+1):
            top+=1;v[x,j]=top
            if j>1:f.append([-top,top-1])
    if top<m:return 'capacity UNSAT',len(cap),0,{},dict(calls)
    def card(l,k,lower=False):
        nonlocal top
        if not lower and len(l)<=k:return
        ff=(CardEnc.atleast if lower else CardEnc.atmost)(lits=l,bound=k,top_id=top,encoding=EncType.totalizer)
        top=max(top,ff.nv);f.extend(ff.clauses)
    card(list(v.values()),m,True);card(list(v.values()),m)
    if len(w)==17:card([u for (x,j),u in v.items() if x//2<=t],10-t)
    for x,y in combinations(cap,2):
        if test([x,y]) is False and (x//2!=y//2 or test([y,x]) is False):
            f.append([-v[x,1],-v[y,1]])
    hist=Counter();iterations=0
    with Glucose4(bootstrap_with=f) as master:
        while monotonic()<deadline:
            if not master.solve():return 'master UNSAT',len(cap),iterations,dict(hist),dict(calls)
            M=set(master.get_model());z=Counter(x for (x,j),u in v.items() if u in M)
            projections=set()
            for pref in (0,1):
                projections.add(tuple(sorted(x for x in z for _ in range(z[x]) if (x^1) not in z or x%2==pref)))
            blocked=False
            for ts in sorted(projections,key=lambda p:(-len(p),p)):
                if test(ts) is not False:continue
                for j in reversed(range(len(ts))):
                    u=ts[:j]+ts[j+1:]
                    if test(u) is False:ts=u
                master.add_clause([-v[x,h] for x,h in sorted(Counter(ts).items())])
                hist[len(ts)]+=1;blocked=True;break
            iterations+=1
            if not blocked:
                return ('mixed order unresolved' if len(projections)>1 else 'color timeout'),len(cap),iterations,dict(hist),dict(calls)
    return 'time limit',len(cap),iterations,dict(hist),dict(calls)

B=list(branches());assert len(B)==1257
rng=random.Random(3104)
for a,b in ((8,9),(9,8),(9,9)):
    group=[u for u in B if u[0].count('A')==a and u[0].count('B')==b]
    for w,t in rng.sample(group,4):
        start=monotonic();result=experiment(w,t,12)
        print(w,t,result,'seconds',round(monotonic()-start,2),flush=True)
for s,E in S.values():s.delete()
```
