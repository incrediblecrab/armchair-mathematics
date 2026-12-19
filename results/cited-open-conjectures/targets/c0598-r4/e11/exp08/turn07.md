```python
from itertools import combinations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# A 110-bit slice of the 210 y-translation bits: no edges between
# distinct rows on the same side. Each row is independently C5 or K5;
# all 100 nonoriginal cross-row matching orbits are independent.
t0 = monotonic()
V = range(50)
F = (1 << 50) - 1
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def tr(v,k):
    return v//5*5+(v+k)%5
E = [[-1]*50 for _ in V]  # 0: always in closed neighborhood; -1: never
for u in V:
    E[u][u] = 0
for u,v in combinations(V,2):
    i,j = u//5,v//5
    k = (v-u)%5
    if i == j:
        step = 1 if i<5 else 2
        e = 0 if k in (step,5-step) else i+1
    elif i<5<=j:
        base = ((j-5-i)**2)%5
        choices = [d for d in range(5) if d!=base]
        e = 0 if k==base else 11+4*(5*i+j-5)+choices.index(k)
    else:
        e = -1
    E[u][v] = E[v][u] = e
assert {e for row in E for e in row if e>0} == set(range(1,111))
def graph(M):
    return [sum(1<<v for v,e in enumerate(row) if u!=v and (e==0 or e in M))
            for u,row in enumerate(E)]

s = Solver(name="cadical195")
aux = 110
def var():
    global aux
    aux += 1
    return aux
terms = {}
def term(ls):
    k = tuple(sorted(set(ls)))
    assert k and not set(k).intersection(-l for l in k)
    if len(k)==1:
        return k[0]
    if k not in terms:
        z = terms[k] = var()
        for l in k:
            s.add_clause([-z,l])
    return terms[k]

# At a vertex of one side, two attached three-vertex arms in
# different opposite C5 rows induce a P7. A nonempty proper subset
# of a C5 attaches such an arm iff its complement contains an edge:
# take the first two vertices of a consecutive missing run.
for h in range(10):
    r = 5*h
    bad = []
    for j in (range(5,10) if h<5 else range(5)):
        z = var()
        bad.append(z)
        step = 2 if j>=5 else 1
        for y in range(5):
            a,b = E[r][5*j+y],E[r][5*j+(y+step)%5]
            if a and b:
                s.add_clause([a,b,j+1,z])
    for a,b in combinations(bad,2):
        s.add_clause([-a,-b])

# W^0 row constraints. Constant -1 matrix entries are nonedges in
# every mask and therefore require no literal for robber safety.
def canon(d):
    return min(tuple(sorted(tr(v,k) for v in d)) for k in range(5))
domrows = set()
def nonempty(d):
    d = canon(d)
    if d in domrows:
        return
    domrows.add(d)
    esc = set()
    for w in V:
        es = {E[u][w] for u in d}
        if 0 not in es:
            cond = [-e for e in es if e>0]
            if not cond:
                return
            esc.add(term(cond))
    s.add_clause(sorted(esc))
for i in range(5):
    for j in range(5,10):
        for a in (1,2):
            for b in (1,2):
                for k in range(5):
                    nonempty((5*i,5*i+a,5*j+k,5*j+(k+b)%5))
D = np.array([d for d in combinations(V,4) if d==canon(d)],dtype=np.int16).T
assert D.shape==(4,46060)

# Finite W4 deletion with all legal cop and robber moves. The first
# deletion can often certify an empty winning opening without a full tensor.
def cover(cl,target,avail):
    a = sorted(((cl[u]&target,u) for u in bits(avail)),
               key=lambda v:-v[0].bit_count())
    best = []
    for m,u in a:
        if m and not any(m&~n==0 for n,_ in best):
            best.append((m,u))
    by = {v:[p for p in best if p[0]>>v&1] for v in bits(target)}
    def go(t,n):
        if not t:
            return ()
        if not n:
            return
        w = min(bits(t),key=lambda v:len(by[v]))
        for m,u in by[w]:
            z = go(t&~m,n-1)
            if z is not None:
                return (u,)+z
    return go(target,4)
alive = {}
for c in range(0,50,5):
    for r in V:
        if E[c][r]!=0:
            z = alive[c,r] = var()
            if E[c][r]>0:
                s.add_clause([-z,-E[c][r]])
    s.add_clause([z for (u,r),z in alive.items() if u==c])
def trap(c,r,ds):
    front = {-alive[c,r]} | {-E[c][u] for u in ds if E[c][u]>0}
    for w in V:
        es = {E[u][w] for u in ds}
        if 0 in es or E[r][w]==-1:
            continue
        cond = {-e for e in es if e>0}
        if E[r][w]>0:
            if -E[r][w] in cond:
                continue
            cond.add(E[r][w])
        if not cond:
            raise AssertionError("unconditional escape in claimed trap")
        front.add(term(cond))
    s.add_clause(sorted(front))

def fullW4(g):
    U=np.uint64
    cl=[h|1<<v for v,h in enumerate(g)]
    h=np.array(cl,dtype=U)
    common=h[:,None,None]|h[None,:,None]|h[None,None,:]
    W=np.array([U(F)^(common|h[c]) for c in range(0,50,5)])
    lut=np.zeros((7,256),dtype=U)
    for k in range(7):
        for i in range(1,256):
            v=8*k+(i&-i).bit_length()-1
            lut[k,i]=lut[k,i&(i-1)]|U(cl[v] if v<50 else 0)
    sh=[]
    for b in range(5):
        p=np.array([tr(v,-b) for v in V],dtype=np.int32)
        sh.append(2500*p[:,None,None]+50*p[None,:,None]+p[None,None,:])
    hist=[5*int(np.count_nonzero(W))]
    while hist[-1]:
        R=np.zeros_like(W)
        for k in range(7):
            R |= lut[k,((W>>(8*k))&255).astype(np.uint8)]
        for axis in (1,2,3):
            old=np.moveaxis(R,axis,0)
            new=np.empty_like(old)
            for u in V:
                it=bits(cl[u])
                new[u]=old[next(it)]
                for d in it:
                    new[u] &= old[d]
            R=np.moveaxis(new,0,axis)
        flat=[np.ascontiguousarray(t).ravel() for t in R]
        nw=W.copy()
        for j in range(10):
            for d in bits(cl[5*j]):
                b=d%5
                t=flat[d//5][sh[b]]
                if b:
                    lo=U(sum(1<<v for v in V if v%5<5-b))
                    t=((t&lo)<<b)|((t&(U(F)^lo))>>(5-b))
                nw[j]&=t
        if np.array_equal(nw,W):
            break
        W=nw
        hist.append(5*int(np.count_nonzero(W)))
    return hist

ij=list(combinations(range(7),2))
def pathcuts(g,cap):
    out=set()
    def dfs(v,allow,p):
        if len(p)==7:
            yield p
        else:
            nxt=allow&~(g[v]|1<<v)
            for w in bits(g[v]&allow):
                yield from dfs(w,nxt,p+(w,))
    for r in range(0,50,5):
        ct=0
        for p in dfs(r,F,(r,)):
            c=set()
            for i,j in ij:
                u,v=p[i],p[j]
                assert bool(g[u]>>v&1)==(j==i+1)
                e=E[u][v]
                if e>0:
                    c.add(-e if j==i+1 else e)
            key=tuple(sorted(c))
            if key not in out:
                out.add(key)
                ct+=1
                if ct>=cap:
                    break
    return out

# Independently translate the row indices of the two sides, and dilate
# both by the same nonzero a. The y shear below preserves the parabola
# matching; check all pair statuses before using the symmetry.
perms=[]
for a in (1,2,3,4):
    for b in range(5):
        for t in range(5):
            p=[]
            for v in V:
                h=v//25
                x,y=v//5%5,v%5
                p.append(25*h+5*((a*x+t+b*h)%5)+(a*a*y+2*a*b*x+b*b*h)%5)
            q=[0]*111
            for u,v in combinations(V,2):
                e,f=E[u][v],E[p[u]][p[v]]
                if e<=0:
                    assert e==f
                else:
                    assert f>0 and q[e] in (0,f)
                    q[e]=f
            assert sorted(q)==list(range(111))
            perms.append(q)
parts={}
for m in range(1024):
    if m not in parts:
        orbit={sum(1<<(q[j+1]-1) for j in bits(m)) for q in perms}
        for z in orbit:
            parts[z]=m
branches=sorted(set(parts.values()),key=lambda z:(z.bit_count(),z))
weights=Counter(parts.values())
learned=set()
stats=Counter()
cleared=[]
unresolved=[]
deep=[]
certificate=None
print("110 bits; internal-mask symmetry classes",len(branches),
      "setup seconds",round(monotonic()-t0,2),flush=True)
for m in branches:
    if monotonic()-t0>235:
        break
    ass=[j+1 if m>>j&1 else -j-1 for j in range(10)]
    begin=monotonic()
    status="branch budget"
    # Keep one hard branch from starving the other internal patterns.
    allowance=36 if m==0 else 8
    while monotonic()-begin<allowance and monotonic()-t0<237:
        s.conf_budget(1800)
        ans=s.solve_limited(assumptions=ass)
        if ans is None:
            stats["SAT budget returns"]+=1
            continue
        if not ans:
            status="exhausted"
            cleared.append(m)
            break
        M={u for u in s.get_model() if u>0}
        g=graph(M)
        cl=[h|1<<v for v,h in enumerate(g)]
        h=np.array(cl,dtype=np.uint64)
        hit=np.flatnonzero((h[D[0]]|h[D[1]]|h[D[2]]|h[D[3]])==F)
        # Interleave both constraints; neither a seed-path cut nor a
        # domination cut is inferred merely from failure of local evasion.
        cs=pathcuts(g,2)
        for c in cs:
            if c in learned:
                continue
            for q in perms[::5]:
                z=tuple(sorted(q[l] if l>0 else -q[-l] for l in c))
                if z not in learned:
                    learned.add(z)
                    s.add_clause(z)
        if cs:
            stats["P7 models"]+=1
        if len(hit):
            stats["W0 dominated models"]+=1
            for ii in hit[::max(1,len(hit)//24)][:32]:
                nonempty(tuple(map(int,D[:,ii])))
        if cs or len(hit):
            continue
        cuts=0
        for (c,r),z in alive.items():
            if z in M:
                ds=cover(cl,cl[r],cl[c])
                if ds is not None:
                    trap(c,r,ds)
                    cuts+=1
        if cuts:
            stats["P7-free undominated W1 cut models"]+=1
            stats["W1 state cuts"]+=cuts
        else:
            mask=sum(1<<(e-1) for e in range(1,111) if e in M)
            hist=fullW4(g)
            deep.append((hex(mask),hist))
            print("full unrestricted W4",deep[-1],flush=True)
            if hist[-1]==50**4:
                certificate=(hex(mask),list(map(hex,g)),hist)
                status="counterexample"
                break
            assert hist[-1]==0
            s.add_clause([-e if e in M else e for e in range(1,111)])
    if status=="branch budget":
        unresolved.append(m)
    print("clique-row mask",hex(m),"orbit size",weights[m],status,
          "seconds",round(monotonic()-begin,2),flush=True)
    if certificate:
        break
print("exhausted internal masks including symmetry",sum(weights[m] for m in cleared),
      "/ 1024; each represents 2^100 cross choices")
print("exhausted representatives",list(map(hex,cleared)),"timed out",list(map(hex,unresolved)))
print("counts",dict(stats),"path clauses",len(learned),"W0 row constraints considered",len(domrows))
print("deeper cases",deep,"counterexample",certificate,"elapsed",round(monotonic()-t0,2))
```
