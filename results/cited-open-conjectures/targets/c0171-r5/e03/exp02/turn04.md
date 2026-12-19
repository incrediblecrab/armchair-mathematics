```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import isqrt
import networkx as nx
import sympy as sp

Q = 10**22

@lru_cache(None)
def lb(p):
    return isqrt(Q*Q//p)

def score(P,r):
    P = tuple(sorted(P))
    v = sum(lb(p) for p in P)-Q*r
    return v,v+len(P),P,r

@lru_cache(None)
def ex(P,r):
    return sum(k/sp.sqrt(p) for p,k in Counter(P).items())-r

def cmp(x,y):
    if x[1]<y[0]: return -1
    if y[1]<x[0]: return 1
    if x[2:]==y[2:]: return 0
    return int(sp.sign(sp.expand(ex(*x[2:])-ex(*y[2:]))))

zero,one=score((),0),score((),-1)

# First check a uniform exclusion for high-overlap fans whose chord
# graph has radius <=2. h counts all chord terminals; D=h+1 bounds
# every core degree. Compress just the longest arc to length 2.
# The resulting index is precisely R(H) - (longest-2)/2.
# For endpoints of degrees in [j,D], 2*a*b >= gamma_j*(a*a+b*b).
# The loss in using gamma_2 rather than gamma_3 is charged only
# to degree-2 incident edges, with total squared mass <=5*t/3
# when there are t degree-2 vertices (each hub degree is >=3).
def gamma(j,D):
    return 2*sp.sqrt(j*D)/(j+D)

for h in (8,9,10):
    D=h+1
    g2,g3=gamma(2,D),gamma(3,D)
    assert 5*g2-2*g3>0
    compressed=h*g3/2+(5*g2-2*g3)/6   # t >= 1
    leaf=(1-1/(2*sp.sqrt(2)))/sp.sqrt(D+1)
    # A standalone leaf has delta R =
    # [1 - sum_neighbor(a)/(d*(sqrt(1+1/d)+1))]/sqrt(d+1).
    # All old neighbors have degree >=2; simultaneous corrections >=0.
    assert compressed+leaf>4 and h*g3/2>3
    print("radius<=2, terminals",h,"certified augmented gap >=",
          sp.expand(compressed+leaf-4),flush=True)

# For h>=11, the coarser all-edge bound on the compressed graph is
# (h+1)*sqrt(2*(h+1))/(h+3), increasing. With no subdivided arc
# use h*gamma_3/2, also increasing.
x=sp.symbols('x',positive=True)
coarse=(x+1)*sp.sqrt(2*(x+1))/(x+3)
direct=x*sp.sqrt(3*(x+1))/(x+4)
assert sp.factor(sp.diff(coarse,x)).is_positive
assert sp.factor(sp.diff(direct,x)).is_positive
assert coarse.subs(x,11)>4 and direct.subs(x,11)>3
print("radius<=2, all h>=11: core gap >1",flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b
        s-=b

def adj(n,E):
    A=[0]*n
    for i,j in E:
        assert i!=j and not A[i]&(1<<j)
        A[i]|=1<<j
        A[j]|=1<<i
    return A

def layers(A,i):
    seen=f=1<<i
    while f:
        yield f
        g=0
        for b in bits(f): g|=A[b.bit_length()-1]
        f=g&~seen
        seen|=f

def ef(A):
    v=[tuple(layers(A,i)) for i in range(len(A))]
    return [(len(t)-1,t[-1]) for t in v]

def covers(rows):
    clauses=[]
    for c in sorted(set(rows),key=int.bit_count):
        if not any(t&c==t for t in clauses): clauses.append(c)
    def visit(s,ban):
        opts=[c&~ban for c in clauses if not c&s]
        if not opts:
            private={c&s for c in clauses}
            if all(b in private for b in bits(s)): yield s
            return
        for b in bits(min(opts,key=int.bit_count)):
            yield from visit(s|b,ban)
            ban|=b
    yield from visit(0,0)

h=7
pairs=list(combinations(range(h),2))
idx={p:j for j,p in enumerate(pairs)}
perms=list(permutations(range(h)))
maps=[]
for sg in (1,-1):
    for off in range(h):
        v=tuple((off+sg*i)%h for i in range(h))
        p=tuple(idx[tuple(sorted((v[i],v[j])))] for i,j in pairs)
        a=tuple(v[i] if sg==1 else v[(i+1)%h] for i in range(h))
        maps.append((p,a,sg==1 and off!=0))

st=Counter()
rank=Counter()
seen=set()
best=bestold=None
rec=None
for G in nx.graph_atlas_g():
    if len(G)!=h or not nx.is_connected(G): continue
    if sum(k>=2 for _,k in G.degree())<3: continue
    st["unlabelled_chord_graphs"]+=1
    rc=nx.radius(G)
    D0=[2+G.degree(i) for i in range(h)]
    DD=sorted(D0)
    chord0=sum(lb(D0[i]*D0[j]) for i,j in G.edges())
    # Rearrangement on rim half-edges bounds even the best cyclic
    # order from below. Replacing a direct longest edge ij by the
    # two end contributions costs at least sqrt(2/Dmax)-1/Dmax.
    Dm=DD[-1]
    relaxed=chord0+sum(lb(a*b) for a,b in zip(DD,reversed(DD)))
    relaxed+=2*lb(2*Dm)-(Q+Dm-1)//Dm
    if relaxed>=(rc+2)*Q:
        st["discarded_all_orders"]+=1
        continue
    # Permutations are maps from terminal positions to atlas vertices.
    # In a marked rim, reflection reverses positions 0,...,h-1.
    ge={tuple(sorted(e)) for e in G.edges()}
    marked=set()
    for v in perms:
        if v[0]>v[-1]: continue
        w=sum(1<<j for j,(a,b) in enumerate(pairs)
              if tuple(sorted((v[a],v[b]))) in ge)
        marked.add(w)
    for w in marked:
        C=tuple(p for j,p in enumerate(pairs) if w>>j&1)
        D=[2+sum(i in p for p in C) for i in range(h)]
        mins=[1+int((i,i+1) in C) for i in range(h-1)]
        first0=1+int((0,h-1) in C)
        # Work with R for marked length 2. For other lengths, changing
        # 1 to 2 strictly increases R, and every further step adds 1/2.
        base=chord0+lb(2*D[-1])+lb(2*D[0])
        delta=[]
        for i,m in enumerate(mins):
            d1=lb(D[i]*D[i+1])
            d2=lb(2*D[i])+lb(2*D[i+1])
            base+=d1 if m==1 else d2
            # This difference is between the *integer lower bounds*.
            delta.append(d2-d1)
        if base>=(rc+2)*Q: continue
        def gen(i,p,s):
            if i==h-1:
                yield p,s
                return
            l=mins[i]
            while s<(rc+2)*Q:
                yield from gen(i+1,p+(l,),s)
                s+=delta[i] if l==1 else Q//2
                l+=1
        forms=[]
        for p,a,rot in maps:
            cm=sum(1<<j for j,t in enumerate(p) if w>>t&1)
            forms.append((cm,a,rot))
        for sh,low2 in gen(0,(),base):
            U=sum(sh)
            pos=[0]
            for t in sh: pos.append(pos[-1]+t)
            restE=[(i,i+1) for i in range(U)]+[(pos[i],pos[j]) for i,j in C]
            A0=adj(U+1,restE)
            rest=[]
            for i in range(U+1):
                row=list(layers(A0,i))
                da=next(k for k,f in enumerate(row) if f&1)
                db=next(k for k,f in enumerate(row) if f&(1<<U))
                rest.append((len(row)-1,da+db))
            q=rest[0][1]
            T=2*U+12
            for l in range(max(first0,max(sh)),T+2):
                ls=sh+(l,)
                low=(low2+(l-2)*(Q//2) if l>=2 else
                     low2-lb(2*D[-1])-lb(2*D[0])+lb(D[-1]*D[0]))
                ub=min(rc+l//2,min(max(e,(l+t)//2) for e,t in rest))
                if low>=(ub+1)*Q: continue
                imgs=[(cm,tuple(ls[t] for t in a),rot) for cm,a,rot in forms]
                if any(cm==w and image==ls and rot for cm,image,rot in imgs):
                    continue
                key=min((cm,image) for cm,image,rot in imgs)
                if key in seen: continue
                seen.add(key)
                n=U+l
                E=restE+[(i,(i+1)%n) for i in range(U,n)]
                A=adj(n,E)
                rows=ef(A)
                r=min(e for e,f in rows)
                assert r<=ub
                d=[a.bit_count() for a in A]
                core=score([d[i]*d[j] for i,j in E],r)
                if cmp(core,zero)<0:
                    print("BARE COUNTEREXAMPLE",C,ls,r,Counter(core[2]),flush=True)
                    raise SystemExit
                if cmp(core,one)>=0: continue
                if bestold is None or cmp(core,bestold)<0: bestold=core
                if l>=T:
                    assert r==(l+q)//2
                    used=0
                    for i in (U+1,U+3,U+5):
                        e,f=rows[i]
                        assert e==r and not used&f
                        assert all(b.bit_length()-1>U for b in bits(f))
                        used|=f
                    st["surviving_parity_tails"]+=1
                    continue
                st["surviving_finite"]+=1
                rank[len(C)+1]+=1
                centers=tuple(i for i,(e,f) in enumerate(rows) if e==r)
                st["proper_center_set"]+=len(centers)<n
                opt=None
                for s in covers([rows[i][1] for i in centers]):
                    st["minimal_covers"]+=1
                    S=tuple(b.bit_length()-1 for b in bits(s))
                    dn=[k+((s>>i)&1) for i,k in enumerate(d)]
                    g=score([dn[i]*dn[j] for i,j in E]+[dn[i] for i in S],r+1)
                    if opt is None or cmp(g,opt)<0: opt,ss=g,S
                assert opt is not None
                st["cost_below_one"]+=cmp(opt,core)<0
                if best is None or cmp(opt,best)<0:
                    AE=E+[(v,n+j) for j,v in enumerate(ss)]
                    AA=adj(n+len(ss),AE)
                    dn=[a.bit_count() for a in AA]
                    ecc=[e for e,f in ef(AA)]
                    assert min(ecc)==r+1
                    assert opt==score([dn[i]*dn[j] for i,j in AE],min(ecc))
                    best=opt
                    rec=(C,ls,ss,centers,dict(Counter(core[2])),ecc,dict(Counter(opt[2])))
                    if cmp(best,zero)<0:
                        print("COUNTEREXAMPLE",rec,ex(*best[2:]),flush=True)
                        raise SystemExit
print("h=7",dict(st),"finite survivors by cycle rank",dict(rank))
if bestold is not None: print("minimum old gap below one",ex(*bestold[2:]))
if best is not None: print("minimum optimized finite gap",ex(*best[2:]),rec)
```
