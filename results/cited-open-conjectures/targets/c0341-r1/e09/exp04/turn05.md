```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import random, time
from pysat.solvers import Solver

start=time.monotonic()
rng=random.Random(2610307)
def edge(a,b): return (a,b) if a<b else (b,a)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

core=sorted({edge(i,(i+1)%6) for i in range(6)} |
            {edge(i,p) for i in range(6) for p in (6,7)})
mid={e:8+i for i,e in enumerate(core)}
edges={edge(v,mid[e]) for e in core for v in e}
for p in (6,7):
    for i in range(6):
        f=(p,i,(i+1)%6)
        edges.update(combinations(sorted(mid[edge(a,b)] for a,b in combinations(f,2)),2))
E=sorted(edges)
idx={e:i for i,e in enumerate(E)}
ALL=(1<<72)-1
V=(1<<26)-1
def adj(m):
    A=[0]*26
    for i in bits(m):
        u,v=E[i]; A[u]|=1<<v; A[v]|=1<<u
    return A
N=adj(ALL)
C={3:[],4:[],5:[]}
def dfs(P,m):
    a,b=P[0],P[-1]
    if len(P)>=3 and P[1]<b and N[a]>>b&1:
        C[len(P)].append(m|1<<idx[edge(a,b)])
    if len(P)<5:
        for c in bits(N[b]&~((1<<(a+1))-1)):
            if c not in P: dfs(P+(c,),m|1<<idx[edge(b,c)])
for a in range(26): dfs((a,),0)
assert len(C[3])==48 and len(C[5])==168

def perm(d,s,f):
    q=[(d+s*i)%6 for i in range(6)]+[6+f,7-f]
    q += [mid[edge(q[a],q[b])] for a,b in core]
    return tuple(idx[edge(q[a],q[b])] for a,b in E)
group=[perm(d,s,f) for d in range(6) for s in (1,-1) for f in (0,1)]
def image(m,p): return sum(1<<p[i] for i in bits(m))
@lru_cache(maxsize=25000)
def canon(m): return min(image(m,p) for p in group)

def inds(A,k,limit):
    found=[]
    def visit(P,t,k):
        if not k:
            found.append(t); return
        while P.bit_count()>=k and len(found)<limit:
            b=P&-P; P^=b
            visit(P&~A[b.bit_length()-1],t|b,k-1)
    visit(V,0,k)
    return found

pairs=list(combinations(range(5),2))
Pmask=[(1<<a)|(1<<b) for a,b in pairs]
X=lambda v,c:5*v+c+1
U=lambda i:131+3*i
L=lambda i:132+3*i
H=lambda i:133+3*i
Scol=Solver(name="g4")
add=Scol.add_clause
for v in range(26):
    for d in range(5): add([X(v,c) for c in range(5) if c!=d])
    for t in combinations(range(5),3): add([-X(v,c) for c in t])
add([X(0,0)]); add([X(0,1)])
for i,(u,v) in enumerate(E):
    for c in range(5): add([-U(i),-X(u,c),-X(v,c)])
    for c,d in pairs:
        add([-L(i),-X(u,c),-X(u,d),X(v,c),X(v,d)])
        add([-H(i),-X(u,c),-X(u,d),-X(v,c),-X(v,d)])

def get_col(asm,m):
    if not Scol.solve(assumptions=asm): return None
    pos=set(Scol.get_model())
    P=[sum(1<<c for c in range(5) if X(v,c) in pos) for v in range(26)]
    assert all(t in Pmask for t in P)
    a=b=0
    for i,(u,v) in enumerate(E):
        h=(P[u]&P[v]).bit_count()
        if m>>i&1: assert h==0
        elif h==0: a|=1<<i
        elif h==2: b|=1<<i
    return a,b,P

@lru_cache(None)
def cover(m):
    miss=ALL^m; lo=hi=0; exc=[]
    for c in C[3]:
        t=c&miss; k=t.bit_count()
        assert k>0
        if k==1: lo|=t
        if k==2: exc.append(t)
    for c in C[4]:
        t=c&miss
        if t.bit_count()==1: hi|=t
    assert all(c&miss for c in C[5])
    for t in exc:
        assert t&lo!=t
        if t&lo: hi|=t&~lo
    assert not lo&hi
    free=miss&~(lo|hi)
    F=list(bits(free))
    A=[0]*72
    for t in exc:
        if t&free==t:
            u,v=bits(t); A[u]|=1<<v; A[v]|=1<<u
    @lru_cache(None)
    def cnt(B):
        if not B: return 1
        i=max(bits(B),key=lambda j:(B&A[j]).bit_count())
        if not B&A[i]: return 1<<B.bit_count()
        R=B^(1<<i)
        return cnt(R)+cnt(R&~A[i])
    n=cnt(free)
    fixed=[U(i) for i in bits(m)]+[L(i) for i in bits(lo)]+[H(i) for i in bits(hi)]
    x=get_col(fixed+[y for i in F for y in (L(i),H(i))],m)
    if x is not None:
        a,b,P=x
        assert not a&(lo|free) and not b&(hi|free)
        return n,1,0,len(F)
    names={i:j+1 for j,i in enumerate(F)}
    covered=bad=0
    with Solver(name='g3') as S:
        for i in F: S.add_clause([names[i],-names[i]])
        for t in exc:
            if t&free==t: S.add_clause([-names[i] for i in bits(t)])
        while S.solve():
            pos=set(S.get_model())
            t=sum(1<<i for i in F if names[i] in pos)
            x=get_col(fixed+[L(i) if t>>i&1 else H(i) for i in F],m)
            if x is None:
                bad+=1
                print("LP_NEEDED",f"{m:018x}",f"{lo|t:018x}",flush=True)
                S.add_clause([-names[i] if t>>i&1 else names[i] for i in F])
            else:
                a,b,P=x
                assert not a&(lo|t) and not b&(hi|(free^t))
                S.add_clause([names[i] for i in bits(a&free)]+
                             [-names[i] for i in bits(b&free)])
                covered+=1
    return n,covered,bad,len(F)

def search(label,p,deadline):
    O=[]; unused=ALL
    while unused:
        i=next(bits(unused)); t=0
        while unused>>i&1:
            unused^=1<<i; t|=1<<i; i=p[i]
        O.append(t)
    n=len(O); full=(1<<n)-1
    g={i:j for j,t in enumerate(O) for i in bits(t)}
    def compress(t): return sum(1<<j for j in {g[i] for i in bits(t)})
    def expand(q): return sum(O[j] for j in bits(q))
    central=[h for h in group if all(h[p[i]]==p[h[i]] for i in range(72))]
    induced={tuple(g[h[next(bits(t))]] for t in O) for h in central}
    forb={compress(c) for c in C[3]+C[5]}
    by=[[c for c in forb if c>>j&1] for j in range(n)]
    found=set(); blocked=set(); learned=set()
    trials=0; exhausted=False
    def down(q,idx0):
        m=expand(q)
        if inds(adj(m),12,1): return
        if m not in found:
            assert inds(adj(m),11,1)
            for h in central: found.add(image(m,h))
        for j in bits(q&~((1<<idx0)-1)):
            down(q^(1<<j),j+1)
    with Solver(name='g4',bootstrap_with=[[-j-1 for j in bits(c)] for c in forb]) as S:
        while time.monotonic()<deadline:
            S.conf_budget(30000)
            res=S.solve_limited()
            if res is None: continue
            if not res: exhausted=True; break
            trials+=1
            q=sum(1<<(j-1) for j in S.get_model() if 1<=j<=n)
            B=list(bits(full^q)); rng.shuffle(B)
            for j in B:
                t=q|1<<j
                if all(t&c!=c for c in by[j]): q=t
            wits=inds(adj(expand(q)),12,35)
            if wits:
                ws={compress(sum(1<<idx[(a,b)] for a,b in combinations(bits(T),2)
                                 if (a,b) in idx)) for T in wits}
                assert ws-learned
                for w in sorted(ws-learned,key=int.bit_count)[:12]:
                    for h in induced:
                        z=image(w,h)
                        if z not in learned:
                            learned.add(z)
                            S.add_clause([j+1 for j in bits(z)])
            else:
                assert q not in blocked
                for h in induced:
                    z=image(q,h)
                    if z not in blocked:
                        blocked.add(z)
                        S.add_clause([j+1 for j in bits(full^z)])
                down(q,0)
    reps={canon(m) for m in found}
    counts=Counter()
    for m in sorted(reps):
        t,c,b,f=cover(m)
        counts.update({"paired_configurations":t,"witness_colorings":c,"not_(5:2)":b})
    print(label,"edge_orbits",n,"exhausted",exhausted,"trials",trials,
          "fixed_labeled_seeds",len(found),"unit_classes",len(reps),
          "over_class_reps",dict(counts),"sec",round(time.monotonic()-start,2),flush=True)
    return reps,exhausted

# A nonidentity stabilizer in D6 x C2 contains an element of order 2 or 3.
# List their subgroups up to conjugacy, including the two reflection axes,
# both with and without a pole swap. Restorations need not respect any symmetry.
generators=[('R2',2,1,0),('R3',3,1,0),('swap',0,1,1),('R3swap',3,1,1),
            ('mirror0',0,-1,0),('mirror1',1,-1,0),
            ('mirror0swap',0,-1,1),('mirror1swap',1,-1,1)]
conjugates=set()
for _,d,s,f in generators:
    p=perm(d,s,f)
    for h in group:
        inv={j:i for i,j in enumerate(h)}
        conjugates.add(tuple(h[p[inv[i]]] for i in range(72)))
        conjugates.add(tuple(h[p[p[inv[i]]]] for i in range(72)))
idp=tuple(range(72))
for g in group:
    h=g
    while h!=idp and h not in conjugates: h=tuple(g[h[i]] for i in range(72))
    assert h!=idp or g==idp
allreps=set(); complete=True
for label,d,s,f in generators:
    reps,ex=search(label,perm(d,s,f),min(start+255,time.monotonic()+34))
    allreps.update(reps); complete &= ex
print("all symmetry searches exhausted",complete,"distinct symmetric unit classes",len(allreps),
      "paired configurations over class reps",sum(cover(m)[0] for m in allreps),
      "not_(5:2)",sum(cover(m)[2] for m in allreps),
      "unit size histogram",dict(Counter(m.bit_count() for m in allreps)))
for m in sorted(allreps)[:12]:
    print("sample",f"{m:018x}","completions,witnesses,failures,ambiguous",cover(m))
Scol.delete()
```
