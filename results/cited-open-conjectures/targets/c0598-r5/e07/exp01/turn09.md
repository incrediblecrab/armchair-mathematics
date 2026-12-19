```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic

# Isolate what an exclusive contact forces in ANY size dominating biclique.
# 0=a, 1=b, 2=w (same shore as a, adjacent to b but not a),
# 3=x (opening robber), 4=r (reply to moving the third cop to w).
# Thus a,b,w,x,r is an induced P5. From (a,b,w) the cops can occupy
# any three of a,b,w,x. Each omitted vertex must have a private reply
# adjacent to r: a reply missing all four would extend the P5 to a P6.
# Name these replies 5,6,7 for omitted b,a,w, respectively. They are
# distinct, and form a C5,C6,C4, respectively, with the original path.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(G,m):
    return tuple(g | (((m>>i)&1)<<len(G)) for i,g in enumerate(G))+(m,)

def graph(n,E):
    A=[0]*n
    for i,j in E:
        A[i]|=1<<j
        A[j]|=1<<i
    return tuple(A)

pairs=list(combinations(range(5),2))
pat=defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    code=sum((e in E)<<k for k,e in enumerate(pairs))
    pat[code].add(sum(((i,5) in E)<<i for i in range(5)))

@lru_cache(None)
def coord(n):
    f=(1<<(1<<n))-1
    return tuple((f//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

@lru_cache(None)
def banned(n,s,c):
    B=0
    for m in pat[c]:
        a=(1<<(1<<n))-1
        for j,i in enumerate(s):
            a &= coord(n)[i] if m>>j&1 else ~coord(n)[i]
        B|=a
    return B

@lru_cache(None)
def last5(n):
    out=[]
    for t in combinations(range(n-1),4):
        s=t+(n-1,)
        out.append((s,tuple((s[i],1<<s[j],1<<k) for k,(i,j) in enumerate(pairs))))
    return out

@lru_cache(maxsize=18000)
def extensions(G):
    n=len(G)
    if n<=4: return (1<<(1<<n))-1
    lo=(1<<(n-1))-1
    B=extensions(tuple(g&lo for g in G[:-1]))
    B|=B<<(1<<(n-1))
    for s,proj in last5(n):
        c=sum(w for i,b,w in proj if G[i]&b)
        if c in pat: B &= ~banned(n,s,c)
    return B

def free(G):
    return all((extensions(tuple(g&((1<<i)-1) for g in G[:i]))
                >> (G[i]&((1<<i)-1)))&1 for i in range(5,len(G)))

states=(((0,0,1),3),((0,1,2),4),((0,2,3),5),((1,2,3),6),((0,1,3),7))
def game(G, closed, joint, C, dest):
    n=len(G)
    good=extensions(G)
    if closed:
        touch=0
        for q in (0,1,2,8): touch|=coord(n)[q]
        good &= touch
    full=((1<<n)-1)|(good<<n)
    R=[0]*(n+(1<<n))
    for i in range(n):
        R[i]=G[i]|1<<i|((good&coord(n)[i])<<n)
    for m in bits(good):
        R[n+m]=m | (1<<(n+m)) | ((good&joint[m])<<n)
    T=[full&~(R[x]|R[y]|R[z]) for x,y,z in C]
    req=[(C.index(c),r) for c,r in states]
    @lru_cache(maxsize=6000)
    def reach(B):
        v=0
        for j in bits(B):
            v|=R[j]
            if v==full: break
        return v
    for depth in range(1000):
        dead=tuple(r for i,r in req if not T[i]>>r&1)
        if dead: return depth,dead
        N=[reach(v) for v in T]
        U=[]
        for i,v in enumerate(T):
            for j in dest[i]:
                v &= N[j]
                if not v: break
            U.append(v)
        if T==U: return -1,()
        T=U
    raise AssertionError("iteration limit")

def evaluate(G):
    n=len(G)
    allm=extensions(G)
    joint={m:extensions(add(G,m))>>(1<<n) for m in bits(allm)}
    C=list(combinations_with_replacement(range(n),3))
    ix={c:i for i,c in enumerate(C)}
    cn=[tuple(bits(v|(1<<i))) for i,v in enumerate(G)]
    dest=[tuple({ix[tuple(sorted(d))] for d in product(*(cn[j] for j in c))}) for c in C]
    a=game(G,False,joint,C,dest)
    b=a if a[0]>=0 else game(G,True,joint,C,dest)
    return a,b

forced=[(0,1),(1,2),(2,3),(3,4),(1,5),(4,5),(0,6),(4,6),(2,7),(4,7)]
optional=[(5,6),(5,7),(6,7)]
surv=[]
for e in range(8):
    G=graph(8,forced+[p for j,p in enumerate(optional) if e>>j&1])
    if free(G): surv.append((e,G))
print("three forced holes: allowable masks on (56,57,67)",
      [e for e,G in surv],flush=True)

# r needs a contact q other than w. Allow q on either shore, with all
# optional same-shore edges. If a previously named reply is itself q,
# represent q by an adjacent true twin, which cannot create an induced P6.
# Types with no named Q-neighbor are allowed in the open-Q game. All
# movements of the three named cops, including releasing both anchors,
# are tested; a fixed state in this overapproximation is NOT an evasion.
work=[]
for e,G in surv:
    for m in bits(extensions(G)):
        if not m>>4&1: continue
        for shore in (0,1):
            required=(2 if shore==0 else 5)
            if m&required!=required: continue
            trace=m&7
            induced=trace==required
            work.append((not induced,e,shore,trace,m,G))
stats=defaultdict(Counter)
samples={}
cache={}
end=monotonic()+274
ordered=sorted(work)
print("fourth-contact seeds (including shore labels)",len(ordered),
      "independent-shore seeds",sum(not row[0] for row in ordered),flush=True)
for j,(extra,e,s,t,m,G) in enumerate(ordered):
    if monotonic()>end: break
    key=e,m
    if key not in cache: cache[key]=evaluate(add(G,m))
    op,cl=cache[key]
    # If already killed with open Q, the closed class is excluded at
    # least as early; do not claim its first elimination round was equal.
    label=("open-kill-"+str(op[0]) if op[0]>=0 else
           "closed-only-kill-"+str(cl[0]) if cl[0]>=0 else "both survive")
    stats[e,s,t][label]+=1
    samples.setdefault((e,label),(s,m,op,cl))
else:
    j=len(ordered)
print("processed",j,"of",len(ordered),"distinct games",len(cache),flush=True)
for k,v in sorted(stats.items()):
    print("(leaf-edge mask, q shore, q incidence on a,b,w)",k,dict(v),flush=True)
print("representatives (q shore, q mask on 0..7, open result, closed bound)",
      samples,flush=True)
```
