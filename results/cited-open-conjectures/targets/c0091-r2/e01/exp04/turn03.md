```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, deque
from pysat.solvers import Minisat22
import random, time

start = time.monotonic()
C = range(4)
S = [s for s in product(C, repeat=4) if s[0] != s[1] and s[2] != s[3]]
idx = {s:i for i,s in enumerate(S)}
acts = [[idx[tuple(g[v] for v in s)] for s in S] for g in permutations(C)]
R = sorted({min(a[i] for a in acts) for i in range(len(S))})
lift = [next((k,a) for k,r in enumerate(R) for a in acts if a[r]==i) for i in range(len(S))]
orb = [[(j,sum(1<<u for u in us)) for j in range(len(S))
        if j==min(us:={a[j] for a in acts if a[r]==r})] for r in R]
BAD = list(permutations(C,3)) + [(c,c,c) for c in C]
def choices(n):
    return [[j for j in range(n) if (j-i)%5 in (1,4)] for i in range(n)]
def allp(n):
    ch=choices(n)
    def rec(p,m):
        if len(p)==n:
            yield p
        else:
            for j in ch[len(p)]:
                if not (m>>j)&1: yield from rec(p+(j,),m|1<<j)
    return rec((),0)
def sampler(n):
    ch=choices(n)
    @lru_cache(None)
    def cnt(m):
        return 1 if m.bit_count()==n else sum(cnt(m|1<<j) for j in ch[m.bit_count()] if not (m>>j)&1)
    def sample(rng):
        m=0;p=[]
        for i in range(n):
            t=rng.randrange(cnt(m))
            for j in ch[i]:
                if (m>>j)&1: continue
                q=cnt(m|1<<j)
                if t<q: m|=1<<j;p.append(j);break
                t-=q
        return tuple(p)
    return sample
def one(f,lits):
    f.append(lits)
    f.extend([-a,-b] for a,b in combinations(lits,2))
def matrix(p):
    n=len(p); t=n+2
    def v(i,c): return 4*i+c+1
    f=[]; nbr=[[] for _ in range(2*t)]
    for i in range(2*t): one(f,[v(i,c) for c in C])
    edges=[(b+i,b+i+1) for b in (0,t) for i in range(n+1)]
    for i,j in edges+[(i+1,t+j+1) for i,j in enumerate(p)]:
        nbr[i].append(j); nbr[j].append(i)
        f.extend([-v(i,c),-v(j,c)] for c in C)
    for ns in nbr:
        if len(ns)==1: continue
        assert len(ns)==3
        f.extend([-v(i,c) for i,c in zip(ns,cs)] for cs in BAD)
    def pins(vs,s): return [v(i,c) for i,c in zip(vs,s)]
    outs=[pins((n,n+1,t+n,t+n+1),s) for s in S]
    with Minisat22(bootstrap_with=f) as sol:
        rows=[]
        for k,r in enumerate(R):
            a=pins((0,1,t,t+1),S[r])
            rows.append(sum(mask for j,mask in orb[k] if sol.solve(assumptions=a+outs[j])))
    return tuple(rows)
def diag(M): return sum(1<<k for k,r in enumerate(R) if M[k]>>r&1)
def expand(M):
    def permrow(x,a):
        y=0
        while x:
            b=x&-x; y|=1<<a[b.bit_length()-1]; x-=b
        return y
    return tuple(permrow(M[k],a) for k,a in lift)
def closure(gens):
    FULL=(1<<144)-1
    def make(M):
        F=expand(M)
        @lru_cache(None)
        def row(x):
            z=0
            while x and z!=FULL:
                b=x&-x; z|=F[b.bit_length()-1]; x-=b
            return z
        return row
    ops={M:make(M) for d,M in gens}
    root=(0,tuple(1<<r for r in R)); prev={root:None}; Q=deque([root])
    while Q:
        node=Q.popleft(); d,A=node
        for (e,B),p in gens.items():
            f=ops[B]; key=((d+e)%10,tuple(f(x) for x in A))
            if key in prev: continue
            prev[key]=(node,p)
            if key[0]==5 and not diag(key[1]):
                w=[]
                while prev[key] is not None:
                    key,p=prev[key]; w.append(p)
                return "ZERO",w[::-1]
            Q.append(key)
    return ("exhausted",len(gens),len(prev),sorted(Counter(d for d,M in prev).items()),
            sorted(Counter(diag(M) for d,M in prev if d==5).items()))

rng=random.Random(741015); gens={}
for n in (7,8,10,15):
    if n!=15:
        ps=allp(n)
    else:
        ps=set()
        for sign in (-1,1):
            for _ in range(256):
                h=[rng.sample(range(3),3) for r in range(5)]
                ps.add(tuple(5*h[i%5][i//5]+(i+sign)%5 for i in range(n)))
        sample=sampler(n)
        ps.update(sample(rng) for _ in range(512))
        ps=sorted(ps)
    hist=Counter(); mats=set()
    for p in ps:
        M=matrix(p); hist[diag(M)]+=1; mats.add(M)
        gens.setdefault((n%10,M),p)
        if n==15 and not diag(M): print("ZERO single",p,flush=True)
    print("n",n,"panels",sum(hist.values()),"relations",len(mats),"diagonals",sorted(hist.items()),
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("product search",closure(gens),flush=True)

# Try to certify one common diagonal for *all* 3,794,688 admissible
# 15-panels. The outer solver asks for a matching not yet covered.
n=15; E=[(i,j) for i,js in enumerate(choices(n)) for j in js]
ei={e:k for k,e in enumerate(E)}
f=[]; g=[]
def v(b,i,c): return 4*(b*n+(i%n))+1+c
for b in (0,1):
    for i in range(n):
        one(f,[v(b,i,c) for c in C])
        f.extend([-v(b,i,c),-v(b,i+1,c)] for c in C)
        one(g,[k+1 for k,e in enumerate(E) if e[b]==i])
    f.extend([[v(b,-1,0)],[v(b,0,1)]])
for k,(i,j) in enumerate(E):
    q=8*n+1+k
    f.extend([-q,-v(0,i,c),-v(1,j,c)] for c in C)
    for b,h,l in ((0,i,j),(1,j,i)):
        f.extend([-q,-v(b,h-1,a),-v(b,h+1,c),-v(1-b,l,d)] for a,c,d in BAD)
with Minisat22(bootstrap_with=f) as col, Minisat22(bootstrap_with=g) as outer:
    def witness(req):
        if not col.solve(assumptions=[8*n+1+k for k in sorted(req)]): return None
        m=set(col.get_model())
        return tuple(tuple(next(c for c in C if v(b,i,c) in m) for i in range(n)) for b in (0,1))
    def bad(w):
        A,B=w
        return {k for k,(i,j) in enumerate(E) if A[i]==B[j]
                or len({A[i-1],A[(i+1)%n],B[j]})!=2
                or len({B[j-1],B[(j+1)%n],A[i]})!=2}
    for sign in (-1,1):
        w=witness(k for k,(i,j) in enumerate(E) if (j-i-sign)%5==0)
        print("all sign",sign,"witness",w,"forbidden",len(bad(w)) if w else None,flush=True)
    templates=set(); hist=Counter(); it=0; last=time.monotonic()
    def block(w):
        A,B=w; bs=bad(w)
        # Translate, reflect and swap rails only when the translated
        # seam still has equal colours across rails at both columns.
        for h in range(n):
            for s in (1,-1):
                if A[h]!=B[h] or A[(h-s)%n]!=B[(h-s)%n]: continue
                mapped=[((s*(E[k][0]-h))%n,(s*(E[k][1]-h))%n) for k in bs]
                for swap in (False,True):
                    cl=tuple(sorted(ei[e[::-1] if swap else e]+1 for e in mapped))
                    if cl not in templates:
                        templates.add(cl); outer.add_clause(list(cl))
    while time.monotonic()-start < 255:
        if not outer.solve():
            print("ALL 15-PANELS CERTIFIED seam 0101",it,"iterations",len(templates),"templates",flush=True)
            break
        m=set(outer.get_model()); req={k for k in range(len(E)) if k+1 in m}
        assert len(req)==n
        w=witness(req)
        if w is None:
            p=tuple(j for k,(i,j) in enumerate(E) if k in req)
            print("15-panel lacking seam 0101:",p,"full diagonal mask",diag(matrix(p)),flush=True)
            break
        bs=bad(w); assert not bs&req
        req.update(set(range(len(E)))-bs)
        tries=sorted(bs); rng.shuffle(tries)
        for k in tries:
            if k not in bs: continue
            z=witness(req|{k})
            if z is not None:
                w=z; bs=bad(w); req.update(set(range(len(E)))-bs)
        block(w); hist[len(bs)]+=1; it+=1
        if it<=4:
            print("template",it,"colouring",w,"forbidden",sorted(E[k] for k in bs),flush=True)
        if time.monotonic()-last>35:
            print("cover progress",it,len(templates),sorted(hist.items()),flush=True);last=time.monotonic()
    else:
        print("cover not exhausted",it,len(templates),sorted(hist.items()),flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
