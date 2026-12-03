```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))

b1={}; b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]): h[i]|=1<<j; h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))

def groups(u,cols,S):
    a=[u]
    for i in S: a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a

@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(a%(1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def experiment(y,t,c,seconds=75):
    st=monotonic(); h=add(add(add(cycle,42),64+y),t)
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7),(c,8)]
    n=len(h); top=0
    def var():
        nonlocal top
        top+=1
        return top
    with Solver(name='cadical195') as s:
        put=s.add_clause
        def core(H,guard=None):
            k=len(H); T=traces(H); nt=len(T); U=(1<<nt)-1
            tv={a:var() for a in T}
            cols=[mask(i for i,a in enumerate(T) if a>>j&1) for j in range(k)]
            ok=[[U]*nt for _ in range(2)]
            for S in cb(range(k),4):
                z=key(H,S)
                if z not in b2[0] and z not in b2[1]:continue
                g=groups(U,cols,S)
                for e in range(2):
                    f=[0]*16
                    for a,b in b2[e].get(z,()):f[a]|=g[b]
                    for a,v in enumerate(f):
                        if v:
                            for i in bits(g[a]):ok[e][i]&=~v
            for i,a in enumerate(T):
                for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-tv[a],-tv[T[j]]])
            R=[v|(1<<i)|(cols[i]<<k) for i,v in enumerate(H)]
            R.extend(a|((1<<i|allowed)<<k) for i,(a,allowed) in enumerate(zip(T,ok[1])))
            C=list(cr(range(k),3)); idx={a:i for i,a in enumerate(C)}
            nb=[tuple(bits(a|1<<j)) for j,a in enumerate(H)]
            M=[tuple({idx[tuple(sorted(d))] for d in product(*(nb[i] for i in a))}) for a in C]
            full=(1<<(k+nt))-1
            W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
            sv=[{r:var() for r in bits(w)} for w in W]
            for row in sv:
                put(([-guard] if guard else [])+list(row.values()))
                for r,v in row.items():
                    if r>=k:put([-v,tv[T[r-k]]])
            for d,row in enumerate(sv):
                aux={}
                for j in M[d]:
                    if j==d:continue
                    for r,v in sv[j].items():
                        a=W[d]&R[r]
                        if a not in aux:
                            if a.bit_count()==1:aux[a]=row[a.bit_length()-1]
                            else:
                                aux[a]=var()
                                put([-aux[a]]+[row[w] for w in bits(a)])
                        put([-v,aux[a]])
            # The double-trace exclusion from turn 6 does not require the root state.
            for j,cop in enumerate(C):
                if len(set(cop))!=3:continue
                A=mask(cop)
                if any(H[i]&A for i in cop):continue
                L=[[i for i in range(k) if i not in cop and H[i]&A==A^(1<<v)] for v in cop]
                for B in product(*L):
                    b=mask(B)
                    if any(H[i]&b for i in B):continue
                    for r,v in sv[j].items():
                        if ((H[r] if r<k else T[r-k])&b).bit_count()==2:put([-v])
            return tv,dict(zip(C,sv))
        tv,sv=core(h); T=traces(h); ti={a:i for i,a in enumerate(T)}
        for cops,r in req:put([sv[cops][r]])
        # occ[a][i] means at least i+1 distinct outside vertices have trace a.
        # Counts can saturate at four: the encoded total is a LOWER bound on order.
        occ={a:[v,var(),var(),var()] for a,v in tv.items()}
        for z in occ.values():
            for i in range(1,4):put([-z[i],z[i-1]])
        # Keep two cops on i,j. If the common antineighborhood has at most
        # three vertices, every component is cop-win and the third cop can
        # enter the robber's component and win there. Thus at least four
        # distinct vertices must be missed; this uses no research-log bound.
        for i,j in cb(range(n),2):
            A=(1<<i)|(1<<j)
            missed=sum(not (A&(a|1<<k)) for k,a in enumerate(h))
            need=4-missed
            if need<=0:continue
            z=[v for a,l in occ.items() if not a&A for v in l]
            if len(z)<need:put([]);continue
            cn=CardEnc.atleast(z,bound=need,top_id=top,encoding=EncType.seqcounter)
            top=max(top,cn.nv)
            for clause in cn.clauses:put(clause)
        max_order=35
        with ITotalizer(lits=[v for l in occ.values() for v in l],
                        ubound=max_order-n,top_id=top) as tot:
            top=max(top,tot.top_id)
            for clause in tot.cnf.clauses:put(clause)
            rhs=tuple(tot.rhs)
        def lift(a):
            k=add(h,a); g=tv[a]; sub,sw=core(k,g)
            for q,v in tv.items():
                lo=sub.get(q); hi=sub.get(q+(1<<n))
                children=[w for w in (lo,hi) if w]
                if q!=a:put([-g,-v]+children)
                for w in children:
                    put([-g,-w,v])
                    if q==a:put([-g,-w,occ[q][1]])
                if lo and hi:put([-g,-lo,-hi,occ[q][2 if q==a else 1]])
            ids=list(range(n))+[n+ti[a]]+[n+ti[q% (1<<n)] for q in sub]
            for cops,row in sv.items():
                pre={r:[] for r in row}
                for r,v in sw[cops].items():pre[ids[r]].append(v)
                for r,v in row.items():
                    put([-g,-v]+pre[r])
                    for w in pre[r]:put([-g,-w,v])
        lower=n; lifted=set(); best=None; unknown=0
        # First get the bounded relaxation's threshold or a certified bracket.
        # Subsequently test the same cutoff after refining traces implicated
        # by a small model, retaining all UNSAT lower bounds.
        cutoff=19
        while monotonic()-st<seconds:
            s.conf_budget(2200 if unknown<2 else 5500)
            res=s.solve_limited(assumptions=[-rhs[cutoff-n]])
            if res is False:
                lower=max(lower,cutoff+1)
                print("case",y,t,"certified no order <=",cutoff,"lifts",len(lifted),
                      "sec",round(monotonic()-st,1),flush=True)
                cutoff+=1 if cutoff>=19 else 2
                unknown=0
                if cutoff>max_order:break
            elif res is None:
                unknown+=1
                print("case",y,t,"unknown at",cutoff,"lifts",len(lifted),
                      "sec",round(monotonic()-st,1),flush=True)
                if lower<cutoff and unknown<=2:
                    cutoff=max(lower,(lower+cutoff)//2)
                elif cutoff<max_order and unknown<=4:cutoff+=2
                else:break
            else:
                model={v for v in s.get_model() if v>0}
                support=[(a,sum(w in model for w in occ[a])) for a in T if tv[a] in model]
                size=n+sum(z for a,z in support)
                assert size<=cutoff
                best=(size,support)
                if len(lifted)<16 and monotonic()-st<seconds-2:
                    pool=[a for a,z in support if a not in lifted]
                    if not pool:break
                    q=max(pool,key=lambda a:(sum(row.get(n+ti[a],0) in model for row in sv.values()),
                                             -a.bit_count(),-a))
                    lift(q);lifted.add(q)
                    cutoff=max(lower,min(size,19 if lower<=19 else lower))
                elif size>lower:cutoff=size-1
                else:break
        print("FINAL case",y,t,"certified order >=",lower,"conditioned masks",sorted(lifted),
              "last relaxed model (not a graph)",best,"sec",round(monotonic()-st,1),flush=True)

for y,t,c in [(0,164,(0,1,6)),(21,178,(0,2,3)),(21,242,(0,2,3))]:
    experiment(y,t,c)
```
