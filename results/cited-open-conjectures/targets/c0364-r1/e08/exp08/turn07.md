```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Self-contained: no files from earlier runs are needed.
start = monotonic()
deadline = start + 255

def cell_count(a, b, c, cap):
    if sum(a)+sum(b) != sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells = [(i,j) for i in range(len(a)) for j in range(c[i]-1,a[i]-1,-1)]
    idx = {p:k for k,p in enumerate(cells)}
    steps = [(i,idx.get((i-1,j),-1),idx.get((i,j+1),-1)) for i,j in cells]
    word, used = [0]*len(cells), [0]*len(a)
    def rec(k):
        if k == len(word): return 1
        i,u,v = steps[k]
        ans = 0
        for t in range(word[u]+1 if u>=0 else 0, (word[v] if v>=0 else i)+1):
            if used[t] == b[t] or (t and used[t] == used[t-1]): continue
            word[k] = t
            used[t] += 1
            ans += rec(k+1)
            used[t] -= 1
            if ans >= cap: return cap
        return ans
    return rec(0)

@lru_cache(None)
def small(a,b,c):
    return cell_count(a,b,c,2)

def horn_data():
    rows, masks = [], []
    for r in range(1,8):
        S = list(combinations(range(8),r))
        p = {I:tuple(I[t]-t for t in reversed(range(r))) for I in S}
        ind = {I:np.array([j in I for j in range(8)], dtype=np.int16) for I in S}
        by = {}
        for K in S: by.setdefault(sum(p[K]),[]).append(K)
        for I,J in product(S,repeat=2):
            for K in by.get(sum(p[I])+sum(p[J]),()):
                if small(p[I],p[J],p[K]) == 1:
                    rows.append(np.r_[(ind[I]-ind[K]).cumsum()[:7],
                                      (ind[J]-ind[K]).cumsum()[:7]])
                    masks.append(ind[K])
    assert len(rows)==8499
    for i in range(7):
        a = np.zeros(14,dtype=np.int16)
        a[i]=a[7+i]=1
        rows.append(a)
    H = np.array(rows,dtype=np.int16)
    assert H.min()==0
    V, inv = np.unique(H,axis=0,return_inverse=True)
    perm = np.argsort(np.count_nonzero(V,axis=1),kind="stable")
    V = V[perm]
    inv = np.argsort(perm)[inv.reshape(-1)]
    order = np.argsort(inv,kind="stable")
    starts = np.r_[0,1+np.flatnonzero(np.diff(inv[order]))]
    assert len(starts)==len(V)
    return V,np.array(masks,dtype=np.int16),order,starts

V,K,order,starts = horn_data()

def cost(g):
    run=s=0
    for x in g:
        run=0 if x else run+1
        s+=run
    return s

# Minimal forbidden zero sets. Four positive lambda gaps are necessary
# for a doubled tableau with delayed ones in four distinct rows.
def zero_rules(first):
    bad=[]
    for n in range(8):
        for Z in combinations(range(7),n):
            z=frozenset(Z)
            if any(y<=z for y in bad): continue
            g=[i not in z for i in range(7)]
            if cost(g)>9 or (first and sum(g)<4): bad.append(z)
    return bad
rules = [zero_rules(True),zero_rules(False)]

@lru_cache(maxsize=40000)
def transitions(v,d):
    out=[]
    for keep in product(*(range(x+1) for x in v)):
        z=d-sum(keep)
        if z<0: continue
        w=keep+(z,)
        row=tuple(a-b for a,b in zip(v,keep))
        ballot=tuple(max(0,a-b) for a,b in zip(v,w[1:]))
        out.append((w,row,ballot))
    return out

# At cut i, v[j] is the number of copies of letter j still missing.
# The path stores precisely the strictly subdiagonal tableau entries;
# the content fixes all diagonal entries. Ballot bounds also imply
# diagonal nonnegativity: propagate v[j] <= gap_mu[j]+w[j+1] to
# the final all-zero missing vector.
def tableaux(ds,g,cap=4,ones=None):
    gl,gm=g[:7],g[7:]
    ans=[]; dead=set()
    def visit(i,v,prev,rows,lreq,mreq):
        if i==8:
            ans.append((rows,lreq+mreq))
            return
        key=(i,v,prev)
        if key in dead: return
        old=len(ans)
        for w,row,b in transitions(v,ds[i]):
            if ones is not None and row[0]!=ones[i-1]: continue
            if any(x>y for x,y in zip(b,gm)): continue
            s=h=0
            for j,x in enumerate(row):
                s+=x-(prev[j-1] if j else 0)
                h=max(s,h)
            if h>gl[i-1]: continue
            mnew=tuple(max(x,y) for x,y in zip(mreq[:i],b))+mreq[i:]
            visit(i+1,w,row,rows+(row,),lreq+(h,),mnew)
            if len(ans)==cap: return
        if old==len(ans): dead.add(key)
    visit(1,(ds[0],),(),(),(),(0,)*7)
    return ans

def partition(g):
    return tuple(sum(g[i:]) for i in range(8))

def full(rows,m):
    r=((),)+rows
    return tuple(r[i]+(m[i]-sum(r[j][i] for j in range(i+1,8)),)+(0,)*(7-i)
                 for i in range(8))

rng=np.random.default_rng(832)
tested=0
while tested<100:
    gl=tuple(map(int,rng.integers(0,3,7)))
    gm=tuple(map(int,rng.integers(0,2,7)))
    a,m=partition(gl),partition(gm)
    s=tuple(map(int,rng.permutation(m)))
    c=tuple(x+y for x,y in zip(a,s))
    if any(x<y for x,y in zip(c,c[1:])): continue
    ds=tuple(sum(m[:r])-sum(s[:r]) for r in range(1,9))
    assert len(tableaux(ds,gl+gm))==cell_count(a,m,c,4)
    tested+=1
print("Independent word-count comparisons passed:",tested,flush=True)

class Cutoff(Exception): pass

def check(ds,stats):
    ds=tuple(ds)+(0,)
    U=ds[:7]*2
    diff=np.diff((0,)+ds).astype(np.int16)
    raw=np.r_[2-K@diff,-np.diff(diff)]
    f=np.maximum.reduceat(raw[order],starts)
    pos=f>0
    A,f=V[pos],f[pos]
    # In a top bin g_j>=delta_j, tableaux are independent of g_j.
    # This representative exceeds every positive Horn/order RHS.
    big=4+2*sum(ds)
    assert max(f,default=0)<big
    L=[]; n=0
    for u in U:
        L.append(tuple(range(n+1,n+1+u)))
        n+=u

    with Solver(name="g4") as sat:
        for vs in L:
            for a,b in zip(vs,vs[1:]): sat.add_clause([-b,a])
        sat.add_clause([-L[7][1]])
        for t in (0,1):
            for Z in rules[t]: sat.add_clause([L[7*t+j][0] for j in Z])
        # Swapped first-gap lemma: eta=2 implies normalized mu_1>=4.
        # With three positive mu gaps one obtains >=4 two-unit profiles:
        # either there are four positive gaps or one of the three is >=2.
        for T in combinations(range(7),3):
            sat.add_clause([-L[0][1]]+[-L[7+j][0] for j in T])
        if ds[1]==3:
            for j in (0,7): sat.add_clause([L[j][0]])
        while sat.solve():
            if monotonic()>deadline: raise Cutoff
            model=set(sat.get_model())
            g=tuple(sum(x in model for x in vs) for vs in L)
            rep=tuple(big if x==u else x for x,u in zip(g,U))
            z=np.array(rep,dtype=np.int16)
            lhs=A@z
            viol=np.flatnonzero(lhs<f)
            if len(viol):
                h=int(viol[0])
                room=int(f[h])-1-int(lhs[h])
                clause=[]
                for idx in np.flatnonzero(A[h]):
                    j=int(idx); k=g[j]; c=int(A[h,j])
                    while k<U[j]:
                        jump=c*((big if k+1==U[j] else k+1)-k)
                        if jump>room: break
                        room-=jump; k+=1
                    if k<U[j]: clause.append(L[j][k])
                sat.add_clause(clause)
                stats["Horn/order down-boxes"]+=1
                continue
            ng=z[:7]+z[7:]+np.diff(diff)
            cl,cm,cn=cost(z[:7]),cost(z[7:]),cost(ng)
            if cn>9 or cl+cm+cn>13:
                inds=[j for j in range(14) if not z[j] or not ng[j%7]]
                sat.add_clause([L[j][g[j]] for j in inds if g[j]<U[j]])
                stats["wall down-boxes"]+=1
                continue
            ws=tableaux(ds,g)
            if len(ws)==4:
                req=tuple(map(max,zip(*(t[1] for t in ws))))
                assert all(x<=y for x,y in zip(req,g))
                sat.add_clause([-L[j][x-1] for j,x in enumerate(req) if x])
                stats["four-tableau up-boxes"]+=1
                continue
            stats["exact base count "+str(len(ws))]+=1
            if len(ws)==3:
                a,m=partition(rep[:7]),partition(rep[7:])
                c=tuple(x+y-int(d) for x,y,d in zip(a,m,diff))
                base=[full(w[0],m) for w in ws]
                flat=[sum(b,()) for b in base]
                u=[x-y for x,y in zip(flat[0],flat[2])]
                v=[x-y for x,y in zip(flat[1],flat[2])]
                if any(u[i]*v[j]!=u[j]*v[i] for i,j in combinations(range(64),2)):
                    prof=Counter(tuple(i+1 for i in range(1,8) for _ in range(b[i][0]))
                                 for b in base)
                    assert all(len(p)==2 for p in prof)
                    for Q in combinations([i+2 for i,x in enumerate(g[:7]) if x],4):
                        i,j,k,l=Q
                        if any(p in prof and q in prof for p,q in
                               [((i,j),(k,l)),((i,k),(j,l)),((i,l),(j,k))]): continue
                        stats["unpaired quads tested"]+=1
                        dw=tableaux(tuple(2*x for x in ds),tuple(2*x for x in g),1,
                                    tuple(int(i in Q) for i in range(2,9)))
                        if dw:
                            print("COUNTEREXAMPLE:",a,m,c,"base",base,"quad",Q,
                                  "doubled",full(dw[0][0],tuple(2*x for x in m)),flush=True)
                            return True
            sat.add_clause([lit for j,k in enumerate(g) for lit in
                            (([-L[j][k-1]] if k else [])+([L[j][k]] if k<U[j] else []))])
    return False

# For min=delta_1=2 and mu_1-mu_2<=1, delta_2=2 is impossible
# by the (I,J,K)=({2},{1},{2}) Weyl inequality.
print("Enumerating deficit shells; gap sizes on all three sides are unbounded.",flush=True)
for mx in range(4,9):
    stats=Counter()
    completed=weyl=0
    hit=False
    for tail in product(range(2,mx+1),repeat=6):
        if max(tail)!=mx: continue
        ds=(2,)+tail
        if tail[0]==2:
            weyl+=1
            continue
        local=Counter()
        try:
            if monotonic()>deadline: raise Cutoff
            hit=check(ds,local)
        except Cutoff:
            print("PARTIAL shell",mx,"first unfinished",ds,"SAT-complete",completed,
                  "Weyl-skipped in prefix",weyl,"completed statistics",dict(stats),flush=True)
            raise SystemExit
        if hit: raise SystemExit
        completed+=1
        stats.update(local)
    print("COMPLETE shell",mx,"SAT-complete",completed,"Weyl-skipped",weyl,
          "statistics",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
```
