```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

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
    if not n: return (0,)
    old=traces(tuple(a%(1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad: u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def core(h,s,top,guard=None,learn=False):
    n=len(h); T=traces(h); nt=len(T)
    def var(): top[0]+=1; return top[0]
    tv={t:var() for t in T}
    U=(1<<nt)-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S)
        if k not in b2[0] and k not in b2[1]: continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in b2[e].get(k,()): f[a]|=g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]): ok[e][i]&=~v
    for i,t in enumerate(T):
        for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):
            s.add_clause([-tv[t],-tv[T[j]]])
    pin=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R=pin+[t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1]))]
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<j)) for j,a in enumerate(h)]
    M=[tuple({idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))}) for c in C]
    full=(1<<(n+nt))-1
    W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    sv=[{r:var() for r in bits(w)} for w in W]
    for row in sv:
        s.add_clause(([-guard] if guard else [])+list(row.values()))
        for r,v in row.items():
            if r>=n: s.add_clause([-v,tv[T[r-n]]])
    for d,row in enumerate(sv):
        aux={}
        for c in M[d]:
            if c==d: continue
            for r,v in sv[c].items():
                a=W[d]&R[r]
                if a not in aux:
                    if a.bit_count()==1: aux[a]=row[a.bit_length()-1]
                    else:
                        aux[a]=var()
                        s.add_clause([-aux[a]]+[row[j] for j in bits(a)])
                s.add_clause([-v,aux[a]])
    cuts=[0,0]
    if learn:
        # A losing template has independent cops A and three independent
        # witnesses B with A:B incidence K3,3 minus a perfect matching.
        # The safe robber must not see exactly two B's. Check embeddings
        # with up to one B not pinned, using both edge possibilities when
        # the robber and the missing witness are outside.
        for j,A in enumerate(C):
            if len(set(A))<3: continue
            am=mask(A)
            if any(h[i]&am for i in A): continue
            bb=[[i for i,a in enumerate(h) if i not in A and a&am==am^(1<<k)] for k in A]
            for v,w,z in product(*bb):
                bm=mask((v,w,z))
                if any(h[i]&bm for i in (v,w,z)): continue
                for r,lit in sv[j].items():
                    if r<n and bm>>r&1: continue
                    a=h[r] if r<n else T[r-n]
                    if (a&bm).bit_count()==2:
                        s.add_clause([-lit]);cuts[0]+=1
            for k in range(3):
                for v,w in product(bb[(k+1)%3],bb[(k+2)%3]):
                    if h[v]>>w&1: continue
                    bm=(1<<v)|(1<<w)
                    qs=[(i,t) for i,t in enumerate(T) if t&am==am^(1<<A[k]) and not t&bm]
                    for r,lit in sv[j].items():
                        if r==v or r==w: continue
                        a=h[r] if r<n else T[r-n]
                        need=2-(a&bm).bit_count()
                        if need not in (0,1): continue
                        for i,t in qs:
                            # Outside robber and outside witness are distinct
                            # because their neighborhoods on A differ.
                            forced=(t>>r&1)==need if r<n else not (ok[1-need][r-n]>>i&1)
                            if forced:
                                s.add_clause([-lit,-tv[t]]);cuts[1]+=1
    return (tv,C,sv,cuts)

def link(h,p,ch,t,s):
    n=len(h); T=traces(h); pref=(1<<n)-1
    tv,C,sv,_=p; u,D,sw,_=ch; g=tv[t]
    for q,l in tv.items():
        a=[u[v] for v in (q,q+(1<<n)) if v in u]
        if q!=t:s.add_clause([-g,-l]+a)
        for v in a:s.add_clause([-g,-v,l])
    ti={q:i for i,q in enumerate(T)}
    proj=list(range(n))+[n+ti[t]]+[n+ti[a&pref] for a in u]
    di={c:i for i,c in enumerate(D)}
    for c,row in zip(C,sv):
        back={r:[] for r in row}
        for r,v in sw[di[c]].items():back[proj[r]].append(v)
        for r,l in row.items():
            s.add_clause([-g,-l]+back[r])
            for v in back[r]:s.add_clause([-g,-v,l])

ev=(0,2,4); od=(1,3,5); root=(1,2,3)
def prove_double():
    # Up to dihedral symmetry any double trace on the other parity is 34.
    # From ev,6 play od. Its exhaustive replies were 5,17,21 with bit 6 set.
    h0=add(cycle,34)
    Y=[t for t in traces(h0) if t&64 and not t&42]
    assert set(Y)=={69,81,85}
    results=[]
    for y in Y:
        h=add(h0,y)
        with Solver(name='g4') as s:
            top=[0]; p=core(h,s,top); tv,C,sv,_=p
            a=sv[C.index(ev)][6]; b=sv[C.index(od)][7]
            lift=[]
            # Reuse the known short lift list; if necessary extend adaptively.
            order=[128,228,100,82,210] if y==85 else []
            while True:
                res=s.solve(assumptions=[a,b])
                if not res or len(lift)>=20:break
                model=set(v for v in s.get_model() if v>0)
                pool=[t for t in tv if t not in lift and tv[t] in model]
                if not order and not pool:break
                t=order.pop(0) if order else min(pool,key=lambda t:(t.bit_count(),t))
                ch=core(add(h,t),s,top,tv[t])
                link(h,p,ch,t,s);lift.append(t)
            print("double test",y&63,"states ev/x and od/y",res,"lifts",lift,flush=True)
            results.append(res is False)
    return all(results)

if prove_double():
    for y in (0,21):
        st=monotonic();h=add(add(cycle,42),64+y)
        with Solver(name='g4') as s:
            top=[0];p=core(h,s,top,learn=True);tv,C,sv,cuts=p
            for c,r in [(root,5),(ev,6),(od,7)]:s.add_clause([sv[C.index(c)][r]])
            selected=[]; tot=cuts[:]; T=traces(h)
            while True:
                s.conf_budget(30000);res=s.solve_limited()
                if res is not True or len(selected)>=40 or monotonic()-st>95:break
                model=set(v for v in s.get_model() if v>0)
                pool=[t for t in tv if tv[t] in model and t not in selected]
                if not pool:break
                t=max(pool,key=lambda t:(sum(row.get(8+T.index(t),0) in model for row in sv),
                                         -t.bit_count(),-t))
                ch=core(add(h,t),s,top,tv[t],True)
                link(h,p,ch,t,s);selected.append(t)
                tot=[a+b for a,b in zip(tot,ch[-1])]
            print("learned double-template test",y,"status",res,"lifts",selected,
                  "template clauses",tot,"seconds",round(monotonic()-st,2),flush=True)
```
