```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Focus on the ten surviving w=0 seeds. In this extremal case NO private
# vertices of different colors can be adjacent, for any choice of witnesses.
# Choose r and its switch reply x first. If either is private, use it as
# its color's witness. In every remaining color maximize (adjacent to r,
# adjacent to x) lexicographically. These six choices are independent.
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v
def bm(it): return sum(1<<j for j in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
E=[list(C(range(n),2)) for n in range(7)]
def idx(it): return tuple(E[6].index(e) for e in it)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
paths=set()
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=bm(idx(tuple(sorted(t)) for t in zip(p,p[1:])))
    paths.add(e)
    one[proj(e,idx(E[5]))].add(proj(e,idx((i,5) for i in range(5))))
    t=proj(e,idx(E[4]))
    m,k=(proj(e,idx((i,j) for i in range(4))) for j in (4,5))
    two[e>>14&1][t][m].add(k)
def seed(a,b):
    g=[0]*12
    for i,j in (list(product(range(3),range(3,6)))+[(i,i+6) for i in range(6)]+
                [(h+i,h+j) for h,k in ((0,a),(3,b)) for t,(i,j) in enumerate(E[3]) if k>>t&1]):
        g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)
def add(g,m):
    return tuple(v|((m>>i&1)<<len(g)) for i,v in enumerate(g))+(m,)
@lru_cache(None)
def coord(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(maxsize=24000)
def cube(n,S,h):
    v=(1<<(1<<n))-1
    for i,s in enumerate(S): v &= coord(n,s) if h>>i&1 else ~coord(n,s)
    return v
def color(m):
    q=m&63
    return q.bit_length()-1 if q.bit_count()==1 else -1
def comps(g,S):
    s=bm(S); out=[]
    while s:
        v=s&-s
        while True:
            z=v
            for i in bits(v): z |= s&~g[i]
            if z==v: break
            v=z
        out.append(v); s^=v
    return out
def token(g,t): return (add(g,t[1]),len(g)) if t[0] else (g,t[1])
def group(g):
    out=[]
    for p,q in product(permutations(range(3)),repeat=2):
        f=p+tuple(i+3 for i in q)
        if all((g[i]>>j&1)==(g[f[i]]>>f[j]&1) for i,j in E[6]):
            out.append(f+tuple(i+6 for i in f))
    return out
def image(t,f):
    return (0,f[t[1]]) if not t[0] else (1,bm(f[i] for i in bits(t[1])))
def reps(ts,aut):
    ts=set(ts)
    return sorted(t for t in ts if t==min(image(t,f) for f in aut))
def solve(g,marked,query):
    n=len(g); low=(1<<n)-1; rx=[r for c,r in marked]
    ok=((1<<(1<<n))-1)&~cube(n,tuple(range(6)),0)
    for S in C(range(n),5):
        for h in one.get(pat(g,S),()): ok &= ~cube(n,S,h)
    M=[]; col=[]
    for m in bits(ok):
        i=color(m)
        if i>=0:
            if (m>>6)&63&~(1<<i): continue
            if i+6 not in rx and tuple(m>>r&1 for r in rx)>tuple(g[i+6]>>r&1 for r in rx):
                continue
        M.append(m); col.append(i)
    l=len(M); allm=(1<<l)-1
    see=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    cl=[s|1<<i for i,s in enumerate(g)]
    rel=[[allm]*l for _ in range(2)]
    for S in C(range(n),4):
        t=pat(g,S)
        if all(t not in d for d in two): continue
        groups=[allm]
        for s in S: groups=[v&~see[s] for v in groups]+[v&see[s] for v in groups]
        for e in (0,1):
            for h,hs in two[e].get(t,{}).items():
                if not groups[h]: continue
                bad=0
                for k in hs: bad|=groups[k]
                if bad:
                    keep=~bad
                    for j in bits(groups[h]): rel[e][j]&=keep
    colors=[bm(j for j,f in enumerate(col) if f==i) for i in range(6)]
    private=sum(colors)
    for i,s in enumerate(colors):
        keep=~(private^s)
        for j in bits(s): rel[1][j]&=keep
    comp=[s|t|1<<j for j,(s,t) in enumerate(zip(*rel))]
    adj=[s|(see[i]<<n) for i,s in enumerate(cl)]+[
         m|((s|1<<j)<<n) for j,(m,s) in enumerate(zip(M,rel[1]))]
    def contains(s):
        z=allm
        for i in bits(s): z &= see[i]
        return z
    must=set(); cond=set()
    for k in range(2,6):
        for S in C(range(n),k):
            v=low; z=allm
            for i in S: v&=~cl[i]; z&=~see[i]
            cs=comps(g,S)
            if k>=3 and (k==3 or len(cs)>1) and not v: must.add(z)
            if k<=4:
                applies=contains(v)
                if k!=2:
                    u=0
                    for c in cs: u|=contains(c)
                    applies&=u
                if applies: cond.add((applies,z))
    Cs=list(CR(range(n),3)); pos={c:i for i,c in enumerate(Cs)}
    moves=[{pos[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in c))} for c in Cs]
    pool=allm
    while True:
        old=pool
        for z in must:
            v=z&pool
            if not v: return "obligation",[]
            for j in bits(pool&~v):
                if not comp[j]&v: pool &= ~(1<<j)
        for ap,z in cond:
            v=z&pool
            for j in bits(pool&ap):
                if not rel[0][j]&v: pool &= ~(1<<j)
        if old!=pool: continue
        full=low|(pool<<n)
        T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
        while all(T):
            if any(not (T[pos[c]]>>r&1) for c,r in marked): return "root",[]
            H={}
            for t in set(T):
                z=0
                for j in bits(t):
                    z|=adj[j]
                    if z&full==full: break
                H[t]=z
            U=[]
            for t,ds in zip(T,moves):
                v=t
                for d in ds:
                    v &= H[T[d]]
                    if not v: break
                U.append(v)
            if T==U: break
            T=U
        if not all(T): return "opening",[]
        obs={t>>n for t in T if not t&low}
        # Require simultaneous availability of all replies to each marked
        # state, not just nonempty openings. This includes arbitrary moves
        # onto x with two opposite-shore cops and safe named replies into Q.
        for c,r in marked:
            for d in moves[pos[c]]:
                reply=T[d]&adj[r]
                if not reply: return "reply",[]
                if not reply&low: obs.add(reply>>n)
        newobs=obs-must
        must.update(newobs)
        if not newobs: break
    t=T[pos[query]]
    if marked: t &= adj[marked[0][1]]
    return "live",[(0,j) if j<n else (1,M[j-n]) for j in bits(t)]

A=(0,1,2); B=(3,4,5)
start=monotonic(); todo=[]; counts=Counter()
for a,b in CR((0,1,3,7),2):
    g=seed(a,b); aut=group(g)
    C0,C1=(A,B) if a==b else (B,A)
    status,roots=solve(g,[],C0)
    assert status=="live"
    rr=reps([t for t in roots if not t[0] or color(t[1])<0],aut)
    left=[]; hist=Counter()
    for t in rr:
        h,r=token(g,t)
        st,xs=solve(h,[(C0,r)],C1)
        if st!="live": hist[st]+=1; continue
        ax=[f+tuple(range(12,len(h))) for f in aut if image(t,f)==t]
        xx=reps([v for v in xs if not v[0] or color(v[1])<0],ax)
        if not xx: hist["no canonical switch"]+=1; continue
        hist["live"]+=1
        left.append((t,len(xx)))
        for v in xx: todo.append((a,b,C0,C1,t,v))
    counts.update(hist)
    print("w=0 shore",a,b,C0,"roots before/after private normalization and symmetry",
          len(roots),len(rr),"classified",dict(hist),"survivors and switch-orbit counts",left,flush=True)
print("root totals",dict(counts),"switch branches",len(todo),"elapsed",round(monotonic()-start,1),flush=True)

# Exhaust smaller shore-shape groups first; explicitly list incomplete groups.
by=defaultdict(list)
for z in todo: by[z[:2]].append(z)
for ab,zz in sorted(by.items(),key=lambda z:(len(z[1]),z[0])):
    hist=Counter(); live=[]
    for a,b,C0,C1,t,v in zz:
        if monotonic()-start>247: break
        h,r=token(seed(a,b),t); f,x=token(h,v)
        assert f[r]>>x&1 and all(pat(f,S) not in paths for S in C(range(len(f)),6))
        # Pinned private witnesses take priority over lexicographic optimization.
        for i in range(6):
            if i+6 in (r,x): continue
            assert not any(color(f[j])==i for j in range(12,len(f)))
        st,_=solve(f,[(C0,r),(C1,x)],C1)
        hist[st]+=1
        if st=="live": live.append((t,v))
    print("joint r,x with both departure families",ab,"of",len(zz),dict(hist),
          "untested",len(zz)-sum(hist.values()),"live examples",live[:6],flush=True)
print("seconds",round(monotonic()-start,1))
```
