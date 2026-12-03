```python
from itertools import combinations as cb, permutations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
from random import Random
import time

# Glue a second required C6 outside the two alternating witnesses of the
# first C6. The two rims are necessarily disjoint, but private neighbors
# may lie on the second rim and its biclique witnesses may already exist.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

def paths(g,cap):
    out=set()
    def dfs(v,avail,seen,k):
        opt=g[v]&avail
        if k==5:
            for z in bits(opt):
                out.add(seen|(1<<z))
                if len(out)>=cap: return
        else:
            for z in bits(opt):
                dfs(z,avail&~g[v],seen|(1<<z),k+1)
                if len(out)>=cap: return
    U=(1<<len(g))-1
    for v in range(len(g)):
        dfs(v,U^(1<<v),1<<v,1)
        if len(out)>=cap: break
    return out

def cycles(g,X,cap):
    out=set()
    def dfs(start,v,seen,avail,d):
        opts=g[v]&avail
        if d>=3:
            for z in bits(opts&g[start]):
                out.add(seen|(1<<z))
                if len(out)>=cap: return
        # A neighbor of start may close the cycle, never extend the path.
        if d<4:
            for z in bits(opts&~g[start]):
                dfs(start,z,seen|(1<<z),avail&~g[v]&~(1<<z),d+1)
                if len(out)>=cap: return
    for s in bits(X):
        later=X&~((2<<s)-1)
        for v in bits(later&g[s]):
            dfs(s,v,(1<<s)|(1<<v),later^(1<<v),2)
            if len(out)>=cap: return out
    return out

rng=Random(70839)
for _ in range(512):
    g=()
    for i in range(9): g=add(g,rng.randrange(1<<i))
    X=rng.randrange(512)
    direct={sum(1<<z for z in q) for k in (4,5) for q in cb(bits(X),k)
            if all(sum(g[z]>>y&1 for y in q)==2 for z in q)}
    assert cycles(g,X,1000)==direct
print("fixed C4/C5 detector: 512 differential checks passed",flush=True)

def forbidden(g,A,B,cap):
    out=set()
    U=(1<<len(g))-1
    residuals={U&~(A|B|g[a]|g[b]) for a,b in product(bits(A),bits(B))}
    for X in residuals:
        out.update(cycles(g,X,cap))
        if len(out)>=cap: break
    return out

def clean(g,D):
    return all(not(g[d]&g[u]) for d in bits(D) for u in bits(g[d]))

def good(g,A,B):
    return clean(g,A|B) and not paths(g,1) and not forbidden(g,A,B,1)

def canon(q):
    imgs=[]
    for s,j in product((-1,1),range(6)):
        p=[(s*i+j)%6 for i in range(6)]+list(range(6,len(q)))
        if j%2:
            for i in (6,8,10): p[i],p[i+1]=p[i+1],p[i]
        out=[0]*len(q)
        for i,row in enumerate(q): out[p[i]]=sum(1<<p[u] for u in bits(row))
        imgs.append(tuple(out))
    return min(imgs)

A0,B0=320,640
g=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
for m in (0,64,21|128,42|320): g=add(g,m)
qs=[g]
for owner in (6,7):
    qs=[add(q,t) for q in qs for t in range(1<<len(q))
        if t&(A0|B0)==1<<owner and clean(add(q,t),A0|B0) and not paths(add(q,t),1)]
roots=Counter(map(canon,qs))
assert (len(roots),sum(roots.values()))==(27,148)

# In any residual rim each biclique vertex either misses the rim or sees
# precisely alternate vertices: a,b,x followed by a rim neighbor and two
# consecutive nonneighbors would induce P6, and consecutive neighbors make
# a triangle at x. The same-shore two-witness case closed in turn 17, so
# each parity's witnesses all belong to one shore, opposite the other.
# Verify the local mask assertion independently.
for h in (4,5,6):
    rim=tuple((1<<((i-1)%h))|(1<<((i+1)%h)) for i in range(h))
    root=add(add(rim,0),1<<h)
    masks=[m for m in range(1,1<<h) if clean(add(root,m|(2<<h)),7<<h)
           and not paths(add(root,m|(2<<h)),1)]
    print("clean rim",h,"nonzero witness masks",masks,flush=True)

@lru_cache(None)
def edgepairs(mask):
    return tuple(cb(bits(mask),2))

def check_partial(g,A,B,rim,owners,deadline):
    # g is the fixed induced seed; the last six rim positions may include
    # already fixed vertices. All marked-D adjacencies are prescribed.
    n=len(g); D=A|B
    E={}
    def put(i,j,val):
        if i>j: i,j=j,i
        assert i!=j
        if (i,j) in E and E[i,j]!=val: return False
        E[i,j]=int(val)
        return True
    for i,j in cb(range(n),2): put(i,j,(g[i]>>j)&1)
    for k,i in enumerate(rim):
        for d in bits(D):
            if not put(i,d,(owners[k%2]>>d)&1): return "inconsistent",0
    for i,j in cb(range(6),2):
        if not put(rim[i],rim[j],(j-i in (1,5))): return "inconsistent",0
    order=max(n,max(rim)+1)
    def mark(i): return sum(1<<d for d in bits(D) if E[min(i,d),max(i,d)])
    ordinary=[i for i in range(order) if not D>>i&1]
    # A biclique vertex without even a provisional private neighbor among
    # these vertices must have a distinct, genuinely new private neighbor.
    for d in bits(D):
        if not any(mark(i)==1<<d for i in ordinary):
            for v in bits(D): put(order,v,v==d)
            ordinary.append(order); order+=1
    for i,j in cb(ordinary,2):
        if mark(i)&mark(j) and not put(i,j,0): return "inconsistent",0
    fixed=[0]*order; var={}
    for i,j in cb(range(order),2):
        if (i,j) not in E: var[i,j]=1+len(var)
        elif E[i,j]:
            fixed[i]|=1<<j; fixed[j]|=1<<i
    nv=len(var)
    with Solver(name="g4") as sat:
        rounds=0
        while time.monotonic()<deadline:
            if not sat.solve(): return "UNSAT",rounds
            rounds+=1
            model={i for i in sat.get_model() if i>0}
            rows=fixed.copy()
            for (i,j),v in var.items():
                if v in model:
                    rows[i]|=1<<j; rows[j]|=1<<i
            bad=forbidden(rows,A,B,90)|paths(rows,130)
            if not bad:
                assert good(rows,A,B)
                return ("SAT",tuple(rows)),rounds
            for mask in bad:
                # The residual choice for a C4/C5 is fixed by D adjacency.
                # Changing an edge outside the six/five/four vertices
                # cannot destroy the particular forbidden induced subgraph.
                sat.add_clause([(-v if v in model else v) for ij in edgepairs(mask)
                                if (v:=var.get(ij)) is not None])
        return "cutoff",rounds

def branches(q,A,B):
    # 8 and 9 see every first-rim vertex between them. The second rim lies
    # outside their closed neighborhoods. All remaining exterior seed
    # vertices (10,11,13) are genuinely private to their respective owners.
    n=len(q); D=A|B
    pins=[i for i in range(n) if i>=6 and not D>>i&1]
    for aa in bits(1): pass
    def options(shore,blocked):
        m=shore&~(1<<blocked)
        out=[(0,False),(0,True)]
        while m:
            out.append((m,False))
            m=(m-1)&(shore&~(1<<blocked))
        return out
    for (oa,seea),(ob,seeb) in product(options(A,8),options(B,9)):
        gg=q; a=A; b=B
        if not oa:
            oa=1<<len(gg); gg=add(gg,b|(21 if seea else 0)); a|=oa
        if not ob:
            ob=1<<len(gg); gg=add(gg,a|(42 if seeb else 0)); b|=ob
        if not good(gg,a,b): continue
        pa=[v for v in pins if gg[v]&(a|b)==oa]
        pb=[v for v in pins if gg[v]&(a|b)==ob]
        assert len(pa)<=1 and len(pb)<=1
        for ea,eb in product([None]+pa,[None]+pb):
            # Dihedral symmetry preserving parity fixes the first old
            # even vertex at 0. An old odd vertex is then at 1 or 3.
            for j in ((1,3) if ea is not None and eb is not None else (1,)):
                rim=[None]*6; rim[0]=ea; rim[j]=eb
                k=len(gg)
                for i in range(6):
                    if rim[i] is None: rim[i]=k; k+=1
                yield gg,a,b,rim,(oa,ob)

start=time.monotonic(); total=Counter(); events=Counter()
for root,mult in roots.items():
    if not good(root,A0,B0):
        total["root forbidden"]+=mult
        continue
    extensions=[]
    for shore,alt in ((1,21),(2,42)):
        for see in (0,alt):
            q=add(root,(B0 if shore==1 else A0)|see)
            a=A0|(4096 if shore==1 else 0); b=B0|(4096 if shore==2 else 0)
            if not good(q,a,b): continue
            # The fifth member cannot see either pinned private neighbor.
            # Its own private neighbor cannot already be in the seed,
            # since all twelve seed vertices are dominated by the first four.
            X=63|(3<<10)
            sub=X
            while True:
                gg=add(q,4096|sub)
                if good(gg,a,b): extensions.append((gg,a,b))
                if not sub: break
                sub=(sub-1)&X
    if not extensions:
        total["no fifth with private neighbor"]+=mult
        continue
    hist=Counter(); rounds=0; survivor=None
    for q,a,b in extensions:
        for gg,aa,bb,rim,owners in branches(q,a,b):
            ans,k=check_partial(gg,aa,bb,rim,owners,start+265)
            rounds+=k
            if isinstance(ans,tuple):
                survivor=(aa,bb,tuple(rim),ans[1]); hist["SAT"]+=1
                break
            hist[ans]+=1
            if ans=="cutoff": break
        if survivor or hist["cutoff"]: break
    key="compatible double rim" if survivor else "cutoff" if hist["cutoff"] else "no compatible double rim"
    total[key]+=mult; events.update(hist)
    print("root",root[-2]&1023,root[-1]&2047,"mult",mult,
          "fifth/private extensions",len(extensions),"SAT branches",dict(hist),
          "rounds",rounds,"status",key,"first compatible object",survivor,
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("labelled verdicts",dict(total),"branch totals",dict(events),flush=True)
```
