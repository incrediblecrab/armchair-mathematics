```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, groupby, product
from math import comb, factorial, prod
import hashlib, time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose3, Minisat22

start = time.monotonic()
N = 13
V = range(N)
profiles = [(r,p,q,l,h) for r,p,q in [(0,4,9),(0,5,8),(0,6,7),(1,5,7),(1,6,6)]
            for l in range(3-r,13-3*r-q) for h in range(q+4*r+l,13+r)]
assert len(profiles) == 14

# Stronger, independently checkable component certificate:
# If the tail copy of u is a leaf for e=u->v, |X_e| cannot be 2.
# Otherwise write X_e={u,w}. At most three out-neighbors of w are possible,
# namely u and S, so w is in P. For u to have four out-neighbors it must
# send to w, to both S vertices and to v. Then u->w is a SECOND heavy arc.
# Dually a head leaf forces |Y_e|>=3. Thus each split leaf has budget 8
# rather than 9 for its incident side (Y at a tail, X at a head).
# Using disjointness as proved in turn 3, every tree with m>=2 and L leaves
# satisfies 11(m-1) <= 8m+2(m-1)-L, i.e. m+L<=9.

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

@cache
def tree_key(adj, cols):
    def rec(v, par):
        z = [rec(w,v) for w in bits(adj[v]) if w != par]
        ks = tuple(sorted(k for k,a in z))
        return (cols[v],ks), prod(a for k,a in z)*prod(factorial(n) for n in Counter(ks).values())
    rr = [rec(i,-1) for i in range(len(adj))]
    k = min(t for t,a in rr)
    return k, sum(a for t,a in rr if t==k)

# Generate colored trees from isolates by adding a leaf; all isomorphism
# decisions use full rooted-tree strings, not hashes.
catalog = defaultdict(list)
layer = [((0,), (s,)) for s in (0,1)]
for n in range(1,8):
    nxt = {}
    for adj,cols in layer:
        if n>1 and n+sum(x.bit_count()==1 for x in adj)>9:
            continue
        catalog[cols.count(0),cols.count(1)].append((adj,cols))
        if n==7:
            continue
        for v in range(n):
            g = tuple(x | ((1<<n) if i==v else 0) for i,x in enumerate(adj))+(1<<v,)
            s = cols+(1-cols[v],)
            nxt.setdefault(tree_key(g,s)[0],(g,s))
    layer=list(nxt.values())

@cache
def onto(length,alphabet):
    return sum((-1)**i*comb(alphabet,i)*(alphabet-i)**length for i in range(alphabet+1))

@cache
def biptrees(a,b,bounded):
    if not a or not b:
        return int(a+b==1)
    if not bounded:
        return a**(b-1)*b**(a-1)
    # Independent labeled tree count: the bipartite Pruefer words have
    # lengths b-1 and a-1; a vertex is a leaf iff its label is absent.
    return sum(comb(a,i)*onto(b-1,i)*comb(b,j)*onto(a-1,j)
               for i in range(a+1) for j in range(b+1) if 2*(a+b)-i-j<=9)

@cache
def labeled(a,b,c,bounded):
    if not c:
        return int(a==b==0)
    if not a:
        return int(b==c)
    return sum(comb(a-1,i-1)*comb(b,j)*biptrees(i,j,bounded)*labeled(a-i,b-j,c-1,bounded)
               for i in range(1,a+1) for j in range(b+1) if a+b-i-j>=c-1)

def expected(r,p,q,h,bounded):
    a,b=p+r,q+r
    z=labeled(a,b,a+b-h,bounded)
    if r:
        z,rem=divmod(z*(a*b-h),a*b)
        assert not rem
    return z

@cache
def forests(r,p,q,h):
    a,b=p+r,q+r
    reps={}
    for ss in combinations_with_replacement(sorted(catalog),a+b-h):
        if tuple(map(sum,zip(*ss)))!=(a,b):
            continue
        pools=[combinations_with_replacement(catalog[s],len(list(gr))) for s,gr in groupby(ss)]
        for groups in product(*pools):
            F=tuple(t for group in groups for t in group)
            H=[(i,v) for i,(g,s) in enumerate(F) for v,c in enumerate(s) if not c]
            T=[(i,v) for i,(g,s) in enumerate(F) for v,c in enumerate(s) if c]
            pos={x:j for j,x in enumerate(H)}
            rows=[sum(1<<pos[i,w] for w in bits(F[i][0][v])) for i,v in T]
            for u,j in (product(range(b),range(a)) if r else [(-1,-1)]):
                if r and rows[u]>>j&1:
                    continue
                marked={T[u],H[j]} if r else set()
                def canon(rev):
                    ts=[tree_key(g,tuple((c^rev)+2*((i,v) in marked) for v,c in enumerate(s)))
                        for i,(g,s) in enumerate(F)]
                    ks=tuple(sorted(k for k,w in ts))
                    return ks,prod(w for k,w in ts)*prod(factorial(m) for m in Counter(ks).values())
                k,aut=canon(0)
                rk=canon(1)[0] if p==q else k
                key=min(k,rk)
                if key in reps:
                    continue
                A=rows.copy()
                if r:
                    A=[x^((1<<j)^(1<<p)) if ((x>>j)^(x>>p))&1 else x for x in A]
                    A[u],A[q]=A[q],A[u]
                w,rem=divmod(factorial(p)*factorial(q),aut)
                assert not rem
                reps[key]=(tuple(A),w*(1+(k!=rk)))
    assert sum(w for A,w in reps.values())==expected(r,p,q,h,True)
    return tuple(sorted(reps.values()))

jobs=[]
for iz,(r,p,q,l,h) in enumerate(profiles):
    f=forests(r,p,q,h)
    print("leaf bound",iz,(r,p,q,l,h),"remaining orbits",len(f),
          "remaining labeled",sum(w for A,w in f),flush=True)
    jobs.extend((iz,A,w) for A,w in f)
assert sum(expected(r,p,q,h,False) for r,p,q,l,h in profiles)==46232031785
print("joint SAT instances",len(jobs),flush=True)

def instance(iz,rows):
    r,p,q,l,h=profiles[iz]
    P=set(range(p)); Q=set(range(p,p+q))
    E=[(p+i,j if j<p else 12) for i,row in enumerate(rows) for j in bits(row)]
    assert len(set(E))==h and all(u!=v and u not in P and v not in Q for u,v in E)
    pool=IDPool()
    C=[]
    def card(a,lo,hi):
        if lo>hi or lo>len(a) or hi<0:
            C.append([]);return
        if lo>0:
            C.extend(CardEnc.atleast(a,bound=lo,vpool=pool,encoding=EncType.seqcounter).clauses)
        if hi<len(a):
            C.extend(CardEnc.atmost(a,bound=hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    A={(u,v):pool.id(('a',u,v)) for u in V for v in V if u!=v and
       (u in P or v in Q or (u,v) in E)}
    for e in E:
        C.append([A[e]])
    for i in V:
        card([a for (u,v),a in A.items() if u==i],3 if i in P else 4,3 if i in P else 12)
        card([a for (u,v),a in A.items() if v==i],3 if i in Q else 4,3 if i in Q else 12)
    light=[(u,v,a) for (u,v),a in A.items() if u in P and v in Q]
    card([a for u,v,a in light],l,l)
    # Removing R and any <=2-r vertices cannot cover all light arcs.
    for Z in combinations(sorted(P|Q),2-r):
        C.append([a for u,v,a in light if u not in Z and v not in Z])

    inc=defaultdict(list)
    for k,(u,v) in enumerate(E):
        inc[u].append((k,v+N)); inc[v+N].append((k,u))
    cap={t:min(12,8+len(ns),8 if len(ns)==1 else 12) for t,ns in inc.items()}
    def budget(t,k):
        group=[t]; seen={t}
        for z in group:
            for j,other in inc[z]:
                if j!=k and other not in seen:
                    seen.add(other);group.append(other)
        return sum(cap[z] for z in group)-11*(len(group)-1)
    sets=[]
    for k,(u,v) in enumerate(E):
        X,Y,S=([pool.id((k,c,i)) for i in V] for c in "xys")
        sets.append((X,Y,S))
        C.extend([[X[u]],[Y[v]]])
        for i in V:
            C.extend([[X[i],Y[i],S[i]],[-X[i],-Y[i]],[-X[i],-S[i]],[-Y[i],-S[i]]])
        W=[i for i in V if i not in (u,v)]
        card([S[i] for i in W],2,2)
        # In a branch of the cut-open tree, each internal edge consumes 11
        # of its total budget; only the indicated side of edge k is extra.
        minx=max(2,11-budget(u,k));maxx=min(9,budget(v+N,k))
        card([X[i] for i in W],minx-1,maxx-1)
        card([Y[i] for i in W],10-maxx,10-minx)
        for (i,j),a in A.items():
            if (i,j)!=(u,v):
                C.append([-X[i],-Y[j],-a])
        # Exact boundary coverage: each required target has a predecessor
        # in X-u; each required source has a successor in Y-v.
        for rev,target,side,excluded in [(False,u,X,u),(True,v,Y,v)]:
            for j in V:
                if j==(u if rev else v):
                    continue
                clause=[] if j==target else [-S[j]]
                for i in V:
                    a=A.get((j,i) if rev else (i,j))
                    if i==excluded or a is None:
                        continue
                    z=pool.id()
                    C.extend([[-z,side[i]],[-z,a]])
                    clause.append(z)
                C.append(clause)
    for t,ns in inc.items():
        for (j,_),(k,_) in combinations(ns,2):
            c=int(t<N)
            for i in V:
                C.append([-sets[j][c][i],-sets[k][c][i]])
    return C,A

def reach(adj,root,Vmask):
    old=0;cur=1<<root
    while cur!=old:
        old=cur
        for i in bits(cur):
            cur |= adj[i]&Vmask
    return cur

def connectivity(adj):
    allv=(1<<N)-1
    fails=set(); good=[]
    for t in range(3):
        for S in combinations(V,t):
            mask=allv^sum(1<<i for i in S)
            ok=True
            for u in bits(mask):
                x=reach(adj,u,mask)
                if x!=mask:
                    fails.add((x,mask^x));ok=False
            good.append((S,ok))
    assert len(good)==92
    return sorted(fails),good

def positive(adj,good):
    print("CANDIDATE out-neighbor masks",adj)
    print("degree pairs (in,out)",[(sum(a>>v&1 for a in adj),adj[v].bit_count()) for v in V])
    print("deletions",good)
    for u in V:
        for v in bits(adj[u]):
            a=adj.copy();a[u]^=1<<v
            for S in combinations([i for i in V if i not in (u,v)],2):
                live=8191^sum(1<<i for i in S);x=reach(a,u,live);y=live^x
                if y>>v&1:
                    assert [(i,j) for i in bits(x) for j in bits(adj[i]&y)]==[(u,v)]
                    print((u,v),"X,S,Y",list(bits(x)),S,list(bits(y)));break
            else:
                raise AssertionError("noncritical arc")
    assert all(ok for S,ok in good)
    assert all(adj[v].bit_count()!=3 or sum(a>>v&1 for a in adj)!=3 for v in V)

def verify(C,proof,sha):
    # Glucose emits DRUP. Ignore deletions: a RUP derivation is still RUP
    # in the stronger database. Require each addition, including the empty
    # clause, to pass propagation in an independent MiniSat instance.
    n=0
    with Minisat22(bootstrap_with=C) as ch:
        for line in list(proof or [])+["0"]:
            if line.startswith("d"):
                continue
            xs=list(map(int,line.split()))
            assert xs and xs[-1]==0
            c=xs[:-1]
            ok,_=ch.propagate(assumptions=[-x for x in c])
            assert not ok, ("not RUP",n,c)
            n+=1;sha.update((line+"\n").encode())
            if not c:
                return n
            ch.add_clause(c)
    raise AssertionError("missing contradiction")

# A bounded solve is never counted as an exclusion. Print enough progress
# to distinguish checked proofs from unattempted or conflict-limited cases.
digest=hashlib.sha256(); done=Counter(); steps=Counter(); pending=[];lazy=0
for serial,(iz,A,w) in enumerate(jobs):
    if time.monotonic()-start>225:
        pending.extend((j,B) for j,B,_ in jobs[serial:]);break
    C,arc=instance(iz,A)
    with Glucose3(bootstrap_with=C,with_proof=True) as g:
        while True:
            g.conf_budget(18000)
            sat=g.solve_limited()
            if sat is None:
                pending.append((iz,A));break
            if sat is False:
                digest.update(bytes((iz,*A)))
                steps[iz]+=verify(C,g.get_proof(),digest);done[iz]+=1;break
            model=set(g.get_model());adj=[0]*N
            for (u,v),a in arc.items():
                if a in model:
                    adj[u]|=1<<v
            cuts,good=connectivity(adj)
            if not cuts:
                positive(adj,good);raise SystemExit
            for x,y in cuts:
                cl=[a for (u,v),a in arc.items() if x>>u&1 and y>>v&1]
                g.add_clause(cl);C.append(cl);lazy+=1
    if serial%25==0:
        print("progress",serial+1,"RUP checked",sum(done.values()),"pending",len(pending),
              "seconds",round(time.monotonic()-start,1),flush=True)
print("checked by profile",sorted(done.items()),"RUP additions",sorted(steps.items()))
print("proof stream SHA256",digest.hexdigest(),"lazy cuts",lazy)
print("unchecked by profile",sorted(Counter(j for j,A in pending).items()),"seconds",round(time.monotonic()-start,2))
```
