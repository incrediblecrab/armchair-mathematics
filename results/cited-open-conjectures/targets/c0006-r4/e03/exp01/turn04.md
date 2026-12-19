```python
from itertools import combinations
from functools import lru_cache
from hashlib import sha256
from math import comb
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Solver

# Let g[0],...,g[h] count the non-path vertices before, between, and
# after the h marked path vertices. If sum(g[a:b+1]) >= t, retain the
# path and exactly t of these extras. This gives a much smaller instance
# with a fixed prefix and suffix of path vertices, but no fixed original
# positions. A checked contradiction implies sum(g[a:b+1]) <= t-1.
start = monotonic()
deadline = start + 245

@lru_cache(None)
def base(n,h):
    p = IDPool()
    E = {ij:p.id(("E",*ij)) for ij in combinations(range(n),2)}
    C = []
    one = p.id("true")
    C.append([one])
    def add(*ls):
        if one not in ls:
            C.append([x for x in ls if x != -one])
    def T(j,r):
        if r <= 1: return one
        if r > min(j+1,h): return -one
        return p.id(("T",j,r))
    for j in range(n):
        ws = []
        for r in range(2,min(j+1,h)+1):
            add(-T(j,r),T(j,r-1))
        for i in range(j):
            w = p.id(("pred",i,j))
            ws.append(w)
            add(-w,E[i,j])
            for r in range(1,min(i+1,h)+1):
                add(-E[i,j],-T(i,r),T(j,r+1))
            for r in range(3,min(j+1,h)+1):
                add(-w,-T(j,r),T(i,r-1))
        add(-T(j,2),*ws)

    def P(i,j): return p.id(("P",i,j))
    for i,m,j in combinations(range(n),3):
        add(-E[i,m],-E[m,j],P(i,j))
        if m-i>=2 and j-m>=2:
            add(-P(i,m),-P(m,j),-E[i,j])

    # The outer witness is some blue a-f-b, a<b<e<f. The inner
    # witness is some blue e-c-d, b<c<d<e. Existence forces each flag;
    # setting flags to actual existence always satisfies the converse.
    def V(k,i,j): return p.id((k,i,j))
    for j in range(n):
        for i in range(1,j):
            add(E[i-1,j],V("left",i,j))
            if i>1: add(-V("left",i-1,j),V("left",i,j))
        for i in range(j-1):
            add(E[i,j-1],V("down",i,j))
            if j>i+2: add(-V("down",i,j-1),V("down",i,j))
    for b in range(1,n):
        for e in range(b+3,n-1):
            o,u = V("outer",b,e),V("inner",b,e)
            add(-V("left",b,e+1),E[b,e+1],o)
            if e+1<n-1: add(-V("outer",b,e+1),o)
            add(-V("down",b+1,e),E[b+1,e],u)
            if b+1<=e-3: add(-V("inner",b+1,e),u)
            add(-o,-u,E[b,e])
    # Redundant direct clauses for short induced intervals.
    for q in combinations(range(n),5):
        a,b,c,d,e=q
        if e-a <= 9: add(-E[a,b],-E[b,c],-E[c,d],-E[d,e],-E[a,e])
    for q in combinations(range(n),6):
        a,b,c,d,e,f=q
        if f-a <= 9: add(E[a,f],E[b,f],E[b,e],E[c,e],E[c,d])
    return C,E,one,T,p

def instance(h,a,b,t):
    n=h+t
    B,E,one,T,p=base(n,h)
    C=B.copy()
    def add(*ls):
        if one not in ls: C.append([x for x in ls if x != -one])
    S=[]
    for i in range(h):
        loc = [i] if i<a else [i+t] if i>=b else range(i,i+t+1)
        row = {j:p.id(("mark",i,j)) for j in loc}
        add(*row.values())
        for s,z in combinations(row.values(),2): add(-s,-z)
        for j,s in row.items():
            add(-s,T(j,i+1))
            add(-s,-T(j,i+2))
        S.append(row)
    for i,row in enumerate(S):
        for j,s in row.items():
            if i+1<h:
                add(-s,*(z for k,z in S[i+1].items() if k>j))
                for k,z in S[i+1].items():
                    if k>j: add(-s,-z,E[j,k])
                    else: add(-s,-z)
            if i+4<h:
                for k,z in S[i+4].items():
                    if k>=j+4: add(-s,-z,-E[j,k])
    return C,E,S

def count(n,mask):
    R={e for i,e in enumerate(combinations(range(n),2)) if mask>>i&1}
    r=sum((a,b) in R and (b,c) in R and (c,d) in R and (d,e) in R and (a,e) in R
          for a,b,c,d,e in combinations(range(n),5))
    u=sum((a,f) not in R and (b,f) not in R and (b,e) not in R and
          (c,e) not in R and (c,d) not in R for a,b,c,d,e,f in combinations(range(n),6))
    ranks=[]
    for j in range(n):
        ranks.append(1+max((ranks[i] for i in range(j) if (i,j) in R),default=0))
    return r,u,ranks

def rup(C,proof):
    steps=0
    with Solver(name="m22",bootstrap_with=C) as ck:
        for line in proof:
            if line.startswith("d"): continue
            ls=list(map(int,line.split()))
            assert ls and ls[-1]==0
            c=ls[:-1]
            assert not ck.propagate(assumptions=[-x for x in c])[0]
            steps+=1
            if not c: return steps
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return steps

found=False
tested={}
best_sat={}
def test(h,a,b,t,budget):
    global found
    key=(h,a,b,t)
    if key in tested: return tested[key]
    n=h+t
    C,E,S=instance(h,a,b,t)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans is False:
            pr=s.get_proof() or []
            steps=rup(C,pr)
            print("BOUND",h,a,b,t-1,"RUP",steps,
                  "sha256",sha256(("\n".join(pr)+"\n").encode()).hexdigest(),flush=True)
        elif ans is True:
            pos=set(s.get_model())
            mask=sum(1<<i for i,v in enumerate(E.values()) if v in pos)
            r,u,ranks=count(n,mask)
            path=[next(j for j,v in row.items() if v in pos) for row in S]
            assert r==u==0 and max(ranks)==h
            assert all((path[i]+1==path[i+1]) for i in range(h-1)
                       if not a<=i+1<=b)
            if n>best_sat.get(h,0) or n==23:
                best_sat[h]=n
                print("SAT",n,h,hex(mask),"path(0-based)",path,
                      f"MC5 {r}/{comb(n,5)} AP6 {u}/{comb(n,6)}",flush=True)
            found |= n==23
    tested[key]=ans
    return ans

# D[i,j] is a proved bound on g[i]+...+g[j-1]. We can restrict
# a bound to a smaller interval or add bounds on adjacent intervals.
def closure(h,bounds):
    m=h+1
    d=[[10**5]*(m+1) for _ in range(m+1)]
    for i in range(m+1): d[i][i]=0
    for a,b,cap in bounds:
        for i in range(a,b+1):
            for j in range(i+1,b+2): d[i][j]=min(d[i][j],cap)
    for w in range(2,m+1):
        for i in range(m+1-w):
            j=i+w
            d[i][j]=min(d[i][j],min(d[i][k]+d[k][j] for k in range(i+1,j)))
    return d

for h,share in [(9,100),(8,76),(7,40),(6,28)]:
    if found or monotonic()>=deadline: break
    stop=min(deadline,monotonic()+share)
    Q=23-h
    bounds=[]
    def attempt(a,b,t,budget):
        if found or monotonic()>=stop: return
        if t<1 or t>Q: return
        d=closure(h,bounds)
        if d[0][h+1]<Q or d[a][b+1]<t: return
        if test(h,a,b,t,budget) is False:
            bounds.append((a,b,t-1))
    # First try splitting the extras at a middle path vertex. Allow
    # asymmetric splits: AP6 is ordered, not reflection-invariant.
    cuts=sorted(range(1,h+1),key=lambda k:abs(2*k-(h+1)))
    for k in cuts:
        left=round(Q*k/(h+1))
        for x in (left,left+1,left-1):
            attempt(0,k-1,x,4500)
            attempt(k,h,Q+1-x,4500)
        if closure(h,bounds)[0][h+1]<Q or monotonic()>=stop: break
    # Sliding shorter intervals supply bounds when an entire half was hard.
    for width in range(1,h+1):
        for a in range(h+2-width):
            b=a+width-1
            target=max(1,round(Q*width/(h+1)))
            for t in (target+1,target,target+2,target-1):
                attempt(a,b,t,3200)
            if monotonic()>=stop: break
        if closure(h,bounds)[0][h+1]<Q or monotonic()>=stop: break
    d=closure(h,bounds)
    print("HEIGHT",h,"extras_needed",Q,"proved_upper",
          d[0][h+1] if d[0][h+1]<10**5 else "not bounded",
          "excluded" if d[0][h+1]<Q else "open",
          "queries",sum(key[0]==h for key in tested),
          "unknown",sum(key[0]==h and val is None for key,val in tested.items()),flush=True)
    base.cache_clear()
print("23-vertex counterexample found:",found,flush=True)
```
