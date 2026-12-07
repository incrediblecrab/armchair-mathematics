```python
from itertools import combinations as cb, permutations, product, combinations_with_replacement as rep
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def mask(xs): return sum(1<<x for x in xs)
def U(n): return (1<<(1<<n))-1
@lru_cache(None)
def col(n,i):
    d=1<<i
    return (((1<<d)-1)<<d)*(U(n)//((1<<(2*d))-1))
@lru_cache(70000)
def cube(n,s,x):
    z=U(n)
    for i in bits(s): z &= col(n,i) if x>>i&1 else ~col(n,i)
    return z
E=list(cb(range(6),2)); F=list(cb(range(4),2))
def graph(a,b,w):
    g=[0]*12
    def add(i,j): g[i]|=1<<j; g[j]|=1<<i
    for i,j in product(range(2),range(2,6)): add(i,j)
    if a: add(0,1)
    for h in bits(b): i,j=F[h]; add(2+i,2+j)
    for i in range(6): add(i,6+i)
    for h in bits(w): i,j=E[h]; add(6+i,6+j)
    return g

left={}
for a in range(2):
    for b in (0,1,3,7,11,12,15,30,31,63): left[a,b]={0,1}
left[0,30].add(512); left[0,31]|={512,16384}; left[0,63].add(512)
left[1,7].add(2); left[1,15].add(2); left[1,30].add(512)
left[1,31]|={2,512,16384}
left[1,63]|={2,35,512,518,615,5632,5646,5871,32256,32286,32767}
assert sum(map(len,left.values()))==61
def perm(m,edges,p):
    return mask(edges.index(tuple(sorted((p[i],p[j])))) for h in bits(m) for i,j in [edges[h]])
def acceptable(a,b,w):
    # Every private transversal gives a surviving seed. Choose our original
    # transversal with the largest possible number of private-private edges.
    out=set()
    for p in permutations(range(4)):
        if perm(b,F,p)!=b: continue
        for sw in (0,1):
            q=(sw,1-sw)+tuple(i+2 for i in p)
            out.update(perm(v,E,q) for v in left[a,b] if v.bit_count()<=w.bit_count())
    return out

one=defaultdict(set)
two=[defaultdict(lambda:defaultdict(set)) for _ in (0,1)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    ed={tuple(sorted(t)) for t in zip(p,p[1:])}
    for k in (4,5):
        h=mask(i for i,e in enumerate(cb(range(k),2)) if e in ed)
        x=mask(i for i in range(k) if (i,k) in ed)
        if k==5: one[h].add(x)
        else: two[int((4,5) in ed)][h][x].add(mask(i for i in range(k) if (i,5) in ed))
def subs(k):
    return [([(i,1<<j) for i,j in cb(t,2)],
             [mask(t[i] for i in bits(m)) for m in range(1<<k)])
            for t in cb(range(12),k)]
S4,S5=subs(4),subs(5)
def pattern(g,ps): return mask(i for i,(u,b) in enumerate(ps) if g[u]&b)
def legal(g):
    z=U(12)^cube(12,63,0)
    for ps,l in S5:
        for y in one.get(pattern(g,ps),()): z &= ~cube(12,l[-1],l[y])
    return z
@lru_cache(None)
def matches(s,x): return tuple(j for j in range(64) if j&s==x)
def relation(g,z,status,pats):
    dlo=[{} for _ in range(64)]
    for h,l in pats:
        s=l[-1]; lo=s&63; hi=s>>6
        for x,ys in two[status].get(h,{}).items():
            forbid=0
            for y in ys: forbid |= cube(12,s,l[y])
            forbid &= z
            if not forbid: continue
            v=l[x]; key=(hi,v>>6)
            for q in matches(lo,v&63):
                d=dlo[q]; d[key]=d.get(key,0)|forbid
    out=[0]*4096
    for q,d in enumerate(dlo):
        bad=[0]*64
        for (s,v),forbid in d.items():
            for j in matches(s,v): bad[j]|=forbid
        for j,f in enumerate(bad):
            x=q+64*j
            if z>>x&1: out[x]=z&~f
    return out

def private(g,w,ok,z):
    incident=[mask(h for h,e in enumerate(E) if i in e) for i in range(6)]
    def replacement(i,x):
        return mask(h for h,(v,u) in enumerate(E)
                    if (v==i and x>>(6+u)&1) or (u==i and x>>(6+v)&1))
    groups=[[] for _ in range(6)]; part={}
    for x in bits(z):
        q=x&63
        if q&(q-1): continue
        i=q.bit_length()-1
        r=replacement(i,x)
        if (w&~incident[i])|r not in ok: z ^= 1<<x
        else:
            groups[i].append(x)
            part[x]=r
    return z,groups,part,incident

def private_pairs(w,ok,groups,part,inc,ad,no):
    for i,j in E:
        ij=1<<E.index((i,j)); base=w&~(inc[i]|inc[j])
        for x in groups[i]:
            v=base|(part[x]&~ij)
            for y in groups[j]:
                t=v|(part[y]&~ij)
                for rel,yes in ((ad,ij),(no,0)):
                    if t|yes not in ok:
                        rel[x]&=~(1<<y); rel[y]&=~(1<<x)

def constraints(g,z):
    fixed=[]; extra=[]
    for k in range(1,6):
        for t in cb(range(12),k):
            s=mask(t); cover=s
            for i in t: cover|=g[i]
            gap=4095^cover
            if gap and k==5: continue
            comps=[]; rem=s
            while rem:
                todo=rem&-rem; h=0
                while todo:
                    h|=todo; nbr=0
                    for i in bits(todo): nbr|=s&~g[i]
                    todo=nbr&~h
                comps.append(h); rem &= ~h
            W=z&cube(12,s,0)
            if not gap and (k<=3 or len(comps)>1):
                fixed.append((s,W))
            if k==5: continue
            trigger=z&cube(12,gap,gap)
            if k>=3 and trigger:
                allowed=0
                for c in comps: allowed |= cube(12,c,c)
                trigger &= allowed
            if trigger: extra.append((s,trigger,W))
    return fixed,extra

def filter_z(z,fixed,extra,ad,no):
    both=[a|b for a,b in zip(ad,no)]
    while True:
        old=z
        for s,W in fixed:
            W &= z
            if not W: return 0,s
            for x in bits(z):
                if not both[x]&W: z^=1<<x
        for s,trigger,W in extra:
            W &= z
            if not W: z &= ~trigger
            else:
                for x in bits(z&trigger):
                    if not no[x]&W: z^=1<<x
        if old==z: return z,None

def game(g,z,ad):
    full=4095|(z<<12)
    near=[m|1<<i for i,m in enumerate(g)]
    rows=[m|((z&col(12,i))<<12) for i,m in enumerate(near)]+[0]*4096
    for x in bits(z): rows[12+x]=x|((ad[x]&z)<<12)
    @lru_cache(None)
    def N(t):
        y=0
        for i in bits(t):
            y |= rows[i]
            if y==full: break
        return y
    C=list(rep(range(12),3)); idx={p:j for j,p in enumerate(C)}
    T=[]
    for i,j,k in C:
        s=(1<<i)|(1<<j)|(1<<k)
        T.append((4095&~(near[i]|near[j]|near[k]))|((z&cube(12,s,0))<<12))
    ci=[idx[0,1,i] for i in range(2,6)]
    di=[idx[a,i,j] for a in (0,1) for i,j in cb(range(2,6),2)]
    nbs=[tuple(bits(m)) for m in near]
    nxt=[tuple(sorted({idx[tuple(sorted(q))] for q in product(nbs[i],nbs[j],nbs[k])},
                      key=lambda d:T[d].bit_count())) for i,j,k in C]
    dep=0
    while True:
        if 0 in T: return ('empty',C[T.index(0)],dep)
        reach=[N(t) for t in T]; out=[]
        for j,s in enumerate(T):
            for d in nxt[j]:
                s &= reach[d]
                if not s: break
            out.append(s)
        if out==T: break
        T=out; dep+=1
    # Root at the C_i with fewest alternatives. Translate old exterior
    # vertices into true-twin types, allowing passes and reuse of replies.
    def clone(s):
        v=s>>12
        for i in bits(s&4095):
            assert i>=6 and z>>near[i]&1
            v |= 1<<near[i]
        return v
    roots=[clone(T[c]) for c in ci]; dest=[clone(T[d]) for d in di]
    i=min(range(4),key=lambda j:roots[j].bit_count())
    return 'open',i+2,roots,dest

def p6(g):
    n=len(g)
    def dfs(p,ok):
        if len(p)==6: return tuple(p)
        u=p[-1]
        for v in bits(ok&g[u]):
            r=dfs(p+[v],ok&~g[u]&~(1<<v))
            if r: return r
    for i in range(n):
        r=dfs([i],((1<<n)-1)^(1<<i))
        if r: return r

def solve_star(g,ad,no,roots,dest,root,limit=600):
    # A satisfying assignment is an actual graph, not merely a collection
    # of pairwise compatible types. Extend only for unmet obligations.
    # Returning UNKNOWN on the node cap never eliminates a root.
    allowed=ad[root]
    def append(graph,x):
        n=len(graph)
        return [m|(((x>>i)&1)<<n) for i,m in enumerate(graph)]+[x]
    orig=append(g,root)
    typed=list(m|(1<<i) for i,m in enumerate(g))+[root]
    calls=0
    def visit(graph,types):
        nonlocal calls
        calls+=1
        if calls>limit: return 'budget',None
        n=len(graph)
        close=[m|1<<i for i,m in enumerate(graph)]
        miss={}
        def choices(u,D):
            if any((D>>types[v])&1 for v in bits(close[u]) if v>=6):
                return True
            return False
        for d,D in enumerate(dest):
            reply=False; partial=[]
            for v in bits(close[12]):
                if v<6 or not D>>types[v]&1: continue
                missing=[j for j,R in enumerate(roots) if not choices(v,R)]
                if not missing:
                    reply=True; break
                partial.append((v,missing))
            if reply: continue
            # Every solution either has a NEW first reply at root, or finishes
            # *one* existing first reply. Branch over this disjunction, not
            # over a purportedly mandatory reverse move from an arbitrary v.
            requests=[(12,D)]
            for v,missing in partial:
                j=min(missing,key=lambda j:(ad[types[v]]&roots[j]).bit_count())
                requests.append((v,roots[j]))
            miss[d]=requests
        if not miss: return 'sat',(graph,types)
        def cost(req): return sum((ad[types[u]]&S).bit_count() for u,S in req)
        requests=min(miss.values(),key=cost)
        for u,S in requests:
            for x in bits(S&ad[types[u]]):
                forced=0; free=0
                for v in range(12,n):
                    a=bool(ad[x]>>types[v]&1); b=bool(no[x]>>types[v]&1)
                    if not a and not b: break
                    if v==u and not a: break
                    if v==u or not b: forced |= 1<<v
                    elif a: free |= 1<<v
                else:
                    if u<12 and not x>>u&1: continue
                    h=free
                    while True:
                        gg=append(graph,x|forced|h)
                        if p6(gg) is None:
                            val,cert=visit(gg,types+[x])
                            if val!='unsat': return val,cert
                        if not h: break
                        h=(h-1)&free
        return 'unsat',None
    # Limit witness count to the actual logical formula size. Instead of an
    # unsafe depth prune, return unknown if an unproductive branch keeps adding copies.
    import sys
    prev=sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(prev,2000))
        return visit(orig,typed),calls
    finally:
        sys.setrecursionlimit(prev)

start=monotonic(); counts=Counter(); details={}; opened=[]
for (a,b),ws in left.items():
    line=[]
    for w in sorted(ws):
        g=graph(a,b,w); ok=acceptable(a,b,w)
        z,groups,part,inc=private(g,w,ok,legal(g))
        pats=[(pattern(g,p),l) for p,l in S4]
        ad=relation(g,z,1,pats); no=relation(g,z,0,pats)
        private_pairs(w,ok,groups,part,inc,ad,no)
        f,e=constraints(g,z)
        z,err=filter_z(z,f,e,ad,no)
        if err is not None:
            key='minimum'; info=tuple(bits(err))
        else:
            val=game(g,z,ad)
            if val[0]=='empty':
                key='empty'; info=val[1:]
            else:
                _,i,roots,dest=val
                key='screen-open'; info=(i,[x.bit_count() for x in roots])
                opened.append((a,b,w,i,roots,dest,ad,no))
        line.append((w,key,info)); counts[key]+=1; details.setdefault(key,(a,b,w,info))
    print("screen",a,b,line,flush=True)
print("screen totals",dict(counts),"seconds",round(monotonic()-start,1),flush=True)

# Audit the coexistence search on roots whose reverse switches can already be
# satisfied on seed + r (or by a bounded number of nodes). Never treat timing
# or depth truncation as UNSAT.
# Give recursion a monotone progress invariant: only add NEW first replies
# when there is no partial first reply, or impose a depth cut yielding budget.
# The following separate bounded exact SAT encoding avoids unproductive copies.
from pysat.solvers import Solver
def local_on_fixed(g,roots,dest,ad,no,i,r):
    G=[v|(((r>>j)&1)<<12) for j,v in enumerate(g)]+[r]
    types=[v|(1<<j) for j,v in enumerate(g)]+[r]
    close=[v|(1<<j) for j,v in enumerate(G)]
    def safe(S,v): return v>=6 and S>>types[v]&1
    good=[v for v in range(6,13) if all(any(safe(R,u) for u in bits(close[v])) for R in roots)]
    return all(any(safe(D,v) and close[12]>>v&1 for v in good) for D in dest)
for a,b,w,i,roots,dest,ad,no in opened:
    R=roots[i-2]; g=graph(a,b,w)
    sat=[r for r in bits(R) if local_on_fixed(g,roots,dest,ad,no,i,r)]
    print("joint-on-seed-plus-root",(a,b,w),i,"root domain",list(bits(R)) if R.bit_count()<=16 else R.bit_count(),
          "certified two-switch trees",len(sat),"first",sat[:1],flush=True)
print("elapsed",round(monotonic()-start,1))
```
