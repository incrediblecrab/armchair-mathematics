```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))

bad1={};bad2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    h=[0]*6
    for i,j in zip(p,p[1:]):h[i]|=1<<j;h[j]|=1<<i
    bad1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    bad2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))

def groups(u,cols,S):
    a=[u]
    for i in S:a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(v%(1<<(n-1)) for v in h[:-1]))
    T=old+tuple(v|(1<<(n-1)) for v in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=bad1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def core(h,req,s,top,guard=None):
    n=len(h);T=traces(h);nt=len(T);U=(1<<nt)-1
    put=s.add_clause
    def var():top[0]+=1;return top[0]
    tv={t:var() for t in T}
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S)
        if all(k not in b for b in bad2):continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in bad2[e].get(k,()):f[a]|=g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]):ok[e][i]&=~v
    for i,t in enumerate(T):
        for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-tv[t],-tv[T[j]]])
    R=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1])))
    C=list(cr(range(n),3));idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
    M=[{idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))} for c in C]
    full=(1<<(n+nt))-1;W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    # The previously checked double-trace exclusion needs no previous root.
    for j,c in enumerate(C):
        if len(set(c))!=3:continue
        A=mask(c)
        if any(h[i]&A for i in c):continue
        L=[[i for i in range(n) if i not in c and h[i]&A==A^(1<<v)] for v in c]
        for B in product(*L):
            b=mask(B)
            if any(h[i]&b for i in B):continue
            W[j]&=~mask(r for r in bits(W[j]) if ((h[r] if r<n else T[r-n])&b).bit_count()==2)
    sv=[{r:var() for r in bits(w)} for w in W]
    for c,r in req:put(([-guard] if guard else [])+([sv[idx[c]][r]] if r in sv[idx[c]] else []))
    for row in sv:
        put(([-guard] if guard else [])+list(row.values()))
        for r,v in row.items():
            if r>=n:put([-v,tv[T[r-n]]])
    for d,row in enumerate(sv):
        aux={}
        for c in M[d]:
            if c==d:continue
            for r,v in sv[c].items():
                a=W[d]&R[r]
                if a not in aux:
                    if a.bit_count()==1:aux[a]=row[a.bit_length()-1]
                    else:
                        aux[a]=var();put([-aux[a]]+[row[z] for z in bits(a)])
                put([-v,aux[a]])
    return tv,dict(zip(C,sv))

def link(h,p,ch,t,s):
    n=len(h);tv,sv=p;u,sw=ch;T=tuple(tv);ti={q:i for i,q in enumerate(T)}
    g=tv[t]
    for q,l in tv.items():
        a=[u[v] for v in (q,q+(1<<n)) if v in u]
        if q!=t:s.add_clause([-g,-l]+a)
        for v in a:s.add_clause([-g,-v,l])
    proj=list(range(n))+[n+ti[t]]+[n+ti[a% (1<<n)] for a in u]
    for c,row in sv.items():
        back={r:[] for r in row}
        for r,v in sw[c].items():
            if proj[r] not in back:s.add_clause([-g,-v])
            else:back[proj[r]].append(v)
        for r,l in row.items():
            s.add_clause([-g,-l]+back[r])
            for w in back[r]:s.add_clause([-g,-w,l])

def run(y,z):
    st=monotonic();h=add(add(add(cycle,42),64+y),z);n=len(h)
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7),((0,1,6) if y==0 else (0,2,3),8)]
    # For y=21 the fourth state is forced by the reply FROM root/5,
    # not from odds/7. No implication about all replies from odds/7 is used.
    with Solver(name='cadical195') as s:
        top=[0];p=core(h,req,s,top);tv,sv=p;T=tuple(tv)
        sides=[[(t,v) for t,v in tv.items() if bool(t&1)==adj] for adj in (True,False)]
        base=[h[0].bit_count(),n-1-h[0].bit_count()]
        rhs=[]
        for side in sides:
            with ITotalizer(lits=[v for t,v in side],ubound=40,top_id=top[0]) as tot:
                top[0]=max(top[0],tot.top_id)
                for clause in tot.cnf.clauses:s.add_clause(clause)
                rhs.append(list(tot.rhs))
        seen=set();LB=base[:]
        for phase in range(4):
            support=[]
            for j in (0,1):
                # Any model with m outside vertices of this polarity has at
                # most m realized distinct trace masks of this polarity.
                lo=LB[j]-base[j];hi=min(32,len(rhs[j])-1);ex=None
                while lo<hi:
                    mid=(lo+hi)//2
                    s.conf_budget(5500)
                    r=s.solve_limited(assumptions=[-rhs[j][mid]])
                    if r is False:
                        lo=mid+1;LB[j]=max(LB[j],base[j]+lo)
                    elif r is True:
                        model={v for v in s.get_model() if v>0}
                        ex=[t for t,v in sides[j] if v in model]
                        hi=min(mid,len(ex))
                    else:
                        # Only UNSAT calls count toward the lower bound.
                        hi=mid
                print("case",y,z,"phase",phase,"adjacent" if j==0 else "nonadjacent",
                      "certified >=",LB[j],"last SAT distinct outside",
                      None if ex is None else len(ex),"elapsed",round(monotonic()-st,2),flush=True)
                if ex:support.extend(ex)
            if monotonic()-st>54 or phase==3:break
            pool=[a for a in set(support) if a not in seen]
            if not pool:break
            # One from each polarity if possible, with small traces first.
            for adj in (True,False):
                a=min((q for q in pool if bool(q&1)==adj),key=lambda q:(q.bit_count(),q),default=None)
                if a is None:continue
                ch=core(add(h,a),req,s,top,tv[a]);link(h,p,ch,a,s);seen.add(a)
        print("ROOT PROFILE",y,z,LB,"lift masks",sorted(seen),flush=True)
        return LB

out=[run(y,z) for y,z in [(0,164),(21,178),(21,242)]]
print("unconditional across the three residual branches: every vertex has at least",
      min(a for a,b in out),"neighbors and at least",min(b for a,b in out),
      "other nonneighbors; sum bound",min(a+b+1 for a,b in out),flush=True)
```
