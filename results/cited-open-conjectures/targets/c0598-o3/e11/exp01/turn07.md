```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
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

def paths6(H,active,limit):
    def dfs(path,cand):
        if len(path)==5:
            for j in bits(cand):
                if path[0]<j: yield path+(j,)
            return
        for j in bits(cand):
            new=active&H[j]&~mask(path)
            for i in path[:-1]: new &= ~H[i]
            new &= ~H[path[-1]]
            yield from dfs(path+(j,),new)
    count=0
    for i in bits(active):
        for p in dfs((i,),active&H[i]):
            yield p
            count+=1
            if count>=limit:return

def run(y,use_log,seconds):
    st=monotonic(); H=add(add(cycle,42),64+y); n=8
    T=traces(H); N=len(T); top=0
    def var():
        nonlocal top
        top+=1
        return top
    with Solver(name='g4') as s:
        put=s.add_clause
        def local(h,g=None):
            k=len(h); tt=traces(h); nt=len(tt); u=(1<<nt)-1
            tv={t:var() for t in tt}
            cols=[mask(i for i,t in enumerate(tt) if t>>j&1) for j in range(k)]
            ok=[[u]*nt for _ in range(2)]
            for S in cb(range(k),4):
                z=key(h,S)
                if z not in b2[0] and z not in b2[1]:continue
                gs=groups(u,cols,S)
                for e in range(2):
                    f=[0]*16
                    for a,b in b2[e].get(z,()):f[a]|=gs[b]
                    for a,v in enumerate(f):
                        if v:
                            for i in bits(gs[a]):ok[e][i]&=~v
            for i,t in enumerate(tt):
                for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):
                    put([-tv[t],-tv[tt[j]]])
            pin=[a|(1<<i)|(cols[i]<<k) for i,a in enumerate(h)]
            R=pin+[t|((a|1<<i)<<k) for i,(t,a) in enumerate(zip(tt,ok[1]))]
            # Conditional use of the connected-domination exclusion in the
            # supplied research log; without it use only elementary triples.
            for S in cb(range(k),6 if use_log else 3):
                sm=mask(S)
                if use_log:
                    v=1<<S[0]
                    for _ in range(5):
                        for i in tuple(bits(v)):v|=sm&h[i]
                    if v!=sm:continue
                if all(sm&(h[i]|1<<i) for i in range(k)):
                    put(([-g] if g else [])+[w for t,w in tv.items() if not t&sm])
            return tv,R
        def game(h,tv,R,g=None):
            k=len(h); tt=traces(h)
            C=list(cr(range(k),3)); idx={c:i for i,c in enumerate(C)}
            nb=[tuple(bits(a|1<<j)) for j,a in enumerate(h)]
            M=[tuple({idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))}) for c in C]
            full=(1<<(k+len(tt)))-1
            W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
            sv=[{r:var() for r in bits(w)} for w in W]
            for row in sv:
                put(([-g] if g else [])+list(row.values()))
                for r,v in row.items():
                    if r>=k:put([-v,tv[tt[r-k]]])
            for d,row in enumerate(sv):
                aux={}
                for c in M[d]:
                    if c==d:continue
                    for r,v in sv[c].items():
                        a=W[d]&R[r]
                        if a not in aux:
                            if a.bit_count()==1:aux[a]=row[a.bit_length()-1]
                            else:
                                aux[a]=var()
                                put([-aux[a]]+[row[j] for j in bits(a)])
                        put([-v,aux[a]])
            return dict(zip(C,sv))
        tv,R=local(H); sv=game(H,tv,R)
        for c,r in [((1,2,3),5),((0,2,4),6),((1,3,5),7)]: put([sv[c][r]])
        children=[]
        for t in T:
            k=add(H,t); vv,rr=local(k,tv[t])
            children.append((k,vv,rr))
            for q,v in tv.items():
                a=[vv[w] for w in (q,q+256) if w in vv]
                if q!=t:put([-tv[t],-v]+a)
                for w in a:put([-tv[t],-w,v])
        # Choose one representative of every realized parent type simultaneously.
        # Its edge to another chosen representative must appear in BOTH local lifts.
        edges={}
        for i,j in cb(range(N),2):
            t,q=T[i],T[j]; e=var()
            edges[8+i,8+j]=e
            for a in (0,1):
                prefix=[-tv[t],-tv[q],-e if a else e]
                for vv,v in [(children[i][1],q),(children[j][1],t)]:
                    w=vv.get(v+(a<<8))
                    put(prefix+([w] if w else []))
        ti={q:i for i,q in enumerate(T)}
        def lift(i):
            t=T[i]; k,vv,rr=children[i]
            sw=game(k,vv,rr,tv[t])
            mp=list(range(8))+[8+i]+[8+ti[q&255] for q in vv]
            for c,row in sv.items():
                back={r:[] for r in row}
                for r,v in sw[c].items():back[mp[r]].append(v)
                for r,v in row.items():
                    put([-tv[t],-v]+back[r])
                    for w in back[r]:put([-tv[t],-w,v])
        rounds=0; cuts=Counter(); lifted=set(); tested=0
        while monotonic()-st<seconds:
            s.conf_budget(18000)
            res=s.solve_limited()
            if res is not True:
                print("TERMINAL",y,"use_log",use_log,"SAT status",res,"rounds",rounds,
                      "path cuts",dict(cuts),"lift masks",[T[i] for i in sorted(lifted)],
                      "secs",round(monotonic()-st,1),flush=True)
                return
            model={v for v in s.get_model() if v>0}
            I=[i for i,t in enumerate(T) if tv[t] in model]
            tested=len(I)
            a=list(H)+[0]*N
            active=255|mask(8+i for i in I)
            for i in I:
                v=8+i;a[v]=T[i]
                for j in bits(T[i]):a[j]|=1<<v
            for i,j in cb(I,2):
                v,w=8+i,8+j
                if edges[v,w] in model:a[v]|=1<<w;a[w]|=1<<v
            seen=0
            for p in paths6(a,active,800):
                q=sorted(v for v in p if v>=8)
                # With <=2 external vertices the lift constraints already
                # forbid a P6 on the simultaneous representatives.
                assert len(q)>=3
                clause=[-tv[T[v-8]] for v in q]
                for v,w in cb(q,2):
                    e=edges[v,w];clause.append(-e if a[v]>>w&1 else e)
                put(clause);cuts[len(q)]+=1;seen+=1
            rounds+=1
            if not seen or rounds%6==0:
                pool=[i for i in I if i not in lifted]
                if not pool:break
                i=max(pool,key=lambda i:(sum(row.get(8+i,0) in model for row in sv.values()),
                                         -T[i].bit_count(),-i))
                lift(i);lifted.add(i)
            if rounds%40==0:
                print("progress",y,use_log,rounds,tested,sum(cuts.values()),len(lifted),flush=True)
        print("budget",y,"use_log",use_log,"rounds",rounds,"last model representatives",tested,
              "path cuts",dict(cuts),"lift masks",[T[i] for i in sorted(lifted)],
              "secs",round(monotonic()-st,1),flush=True)

for y in (0,21):
    run(y,True,55)
    run(y,False,55)
```
