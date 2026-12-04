```python
from itertools import combinations
from functools import cache
from time import monotonic
from random import Random
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
rng = Random(40718)
n = 40
V = range(n)
E = list(combinations(V, 2))
idx = [[0]*n for _ in V]
for t,(i,j) in enumerate(E,1):
    idx[i][j] = idx[j][i] = t
L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
Q = (0,2,4,6,7,32,33,35,37,39)
def seed(i,j):
    a,r = divmod(i,8)
    b,s = divmod(j,8)
    if a == b: return False
    if (a,b) == (0,1): return L[r] <= s
    if (a,b) in ((1,2),(2,3)): return r < s
    if (a,b) == (3,4): return r <= U[s]
    if (a,b) == (0,4): return L[r]+2 > U[s]
    return True

B = {idx[i][j] for i,j in E if seed(i,j)}
mirror = [0]+[idx[39-j][39-i] for i,j in E]
assert len(B)==507 and {mirror[t] for t in B}==B
assert not any(idx[i][j] in B for i,j in combinations(Q,2))
S = Solver(name='cadical195')
cl = S.add_clause
top = len(E)
def fresh():
    global top
    top += 1
    return top

sel = [fresh() for _ in V]
cl(sel)
for x,y in combinations(sel,2): cl([-x,-y])
# With first vertex c, an arc starting at i and ending at j is
# linearly ordered as written exactly when c lies in (j,i] clockwise.
gap = {}
for i in V:
    for j in V:
        if i==j: continue
        g = gap[i,j] = fresh()
        for k in range(1,(i-j)%n+1):
            cl([-sel[(j+k)%n],g])

def totals(xs,cap):
    if len(xs)==1: return [None,xs[0]]
    m=len(xs)//2
    a,b=totals(xs[:m],cap),totals(xs[m:],cap)
    p,q=len(a)-1,len(b)-1
    r=min(p+q,cap)
    z=[None]+[fresh() for _ in range(r)]
    for i in range(p+1):
        for j in range(min(q,r-i)+1):
            k=i+j
            if k:
                cl(([-a[i]] if i else [])+([-b[j]] if j else [])+[z[k]])
            if k<r:
                cl(([a[i+1]] if i<p else [])+([b[j+1]] if j<q else [])+[-z[k+1]])
    return z

A=totals([t for t in range(1,781) if t not in B],19)
D=totals([-t for t in sorted(B)],30)
cl([-A[19]])
cl([-D[30]])
for k in range(12,30): cl([-D[k],A[k-11]])
cl([idx[i][j] for i,j in combinations(Q,2)])

for i,j,k,h,l in combinations(V,5):
    cl([-idx[i][j],-idx[j][k],-idx[k][h],-idx[h][l],-idx[i][l]])

# Cut-independent propagation: in the clockwise blue neighborhood of z,
# longest increasing blue paths have levels 1,2,3, each a red clique of
# size at most nine. These constraints discard no avoiding coloring.
for z in V:
    order=[(z+i)%n for i in range(1,n)]
    rank={v:[fresh() for _ in range(3)] for v in order}
    for v in order:
        e=idx[z][v]
        cl([-e]+rank[v])
        for r in rank[v]: cl([-r,e])
        for r,t in combinations(rank[v],2): cl([-r,-t])
    for u,v in combinations(order,2):
        e=idx[u][v]
        cl([-e,-idx[z][u],-rank[v][0]])
        cl([-e,-rank[u][2],-idx[z][v]])
        cl([-e,-rank[u][1],-rank[v][1]])
    for r in range(3):
        enc=CardEnc.atmost([rank[v][r] for v in order],9,top_id=top,
                           encoding=EncType.seqcounter)
        top=enc.nv
        S.append_formula(enc.clauses)

learned=set()
def block(i,j,es):
    es=tuple(sorted(es))
    key=(i,j,es)
    if key not in learned:
        learned.add(key)
        cl([-gap[i,j],*es])

def separate(c,blue,quota):
    o=[(c+i)%n for i in V]
    f=[[[0]*n for _ in V] for _ in range(2)]
    col=[1]*n
    roots=[]
    for i in reversed(V):
        row=1
        for j in range(i+1,n):
            if idx[o[i]][o[j]] in blue: continue
            l,r=1+col[j],1+row
            f[0][i][j],f[1][i][j]=l,r
            row=max(row,l)
            col[j]=max(col[j],r)
            if l>=10: roots.append((i,j,0))
            if r>=10: roots.append((i,j,1))
    if not roots: return False
    rng.shuffle(roots)
    for it in range(quota):
        i,j,d=roots[it%len(roots)]
        u,v=o[i],o[j]
        es=[]
        for k in range(10,2,-1):
            es.append(idx[o[i]][o[j]])
            if d==0:
                i=rng.choice([h for h in range(i+1,j) if f[1][h][j]>=k-1])
            else:
                j=rng.choice([h for h in range(i+1,j) if f[0][i][h]>=k-1])
            d^=1
        es.append(idx[o[i]][o[j]])
        assert len(set(es))==9 and blue.isdisjoint(es)
        block(u,v,es)
        block(39-v,39-u,[mirror[t] for t in es])
    return True

def certificate(c,blue):
    o=[(c+i)%n for i in V]
    b={(i,j) for i,j in E if idx[o[i]][o[j]] in blue}
    def exact(reverse):
        @cache
        def walk(lo,hi,last,k,low):
            if not k: return 1
            if hi-lo+1<k: return 0
            if low:
                return sum(walk(x+1,hi,x,k-1,False)
                           for x in range(lo,hi-k+2)
                           if last<0 or (x,last) not in b)
            return sum(walk(lo,x-1,x,k-1,True)
                       for x in range(lo+k-1,hi+1)
                       if last<0 or (last,x) not in b)
        return walk(0,n-1,-1,10,not reverse)
    C=sum((i,j) in b and (j,k) in b and (k,h) in b and (h,l) in b and (i,l) in b
          for i,j,k,h,l in combinations(V,5))
    return exact(False),exact(True),C,sorted(b)

assert certificate(0,B)[:3]==(1,1,0)
for c in range(21):
    assert separate(c,B,400)
S.set_phases([t if t in B else -t for t in range(1,781)])
print("ready: variables, clauses, distinct guarded paths, seconds:",
      top,S.nof_clauses(),len(learned),round(monotonic()-start,1),flush=True)

dead=set()
models=Counter()
unknown=Counter()
best=None
passes=0
lastprint=monotonic()
found=False
while monotonic()-start<273 and len(dead)<40 and not found:
    # One shared formula. Periodically solve without cut assumptions;
    # cut-specific UNSAT calls also give reportable partial exclusions.
    work=[None]+[c for c in range(21) if c not in dead]
    for branch in work:
        if monotonic()-start>=273 or len(dead)==40: break
        if branch in dead: continue
        S.conf_budget(min(2400,220*(passes+1)))
        ans=S.solve_limited(assumptions=[] if branch is None else [sel[branch]])
        if ans is None:
            unknown[branch]+=1
        elif not ans:
            if branch is None:
                dead.update(V)
                print("joint UNSAT",flush=True)
                break
            for c in {branch,(-branch)%n}:
                dead.add(c)
                cl([-sel[c]])
            print("excluded cut and mirror:",branch,(-branch)%n,flush=True)
        else:
            pos={x for x in S.get_model() if x>0}
            c,=[i for i in V if sel[i] in pos]
            blue=pos.intersection(range(1,781))
            a,d=len(blue-B),len(B-blue)
            assert a<=18 and d<=a+11
            models[c]+=1
            before=len(learned)
            if not separate(c,blue,96):
                I,R,C,edges=certificate(c,blue)
                print("candidate cut/additions/deletions/counts:",c,a,d,(I,R,C),flush=True)
                assert (I,R,C)==(0,0,0)
                print("RELABELED BLUE EDGES:",edges,flush=True)
                found=True
                break
            assert len(learned)>before
            if best is None or (a+d,a,d,c)<best: best=(a+d,a,d,c)
        if monotonic()-lastprint>35:
            print("progress: excluded, models, guarded paths, budget stops:",
                  len(dead),sum(models.values()),len(learned),sum(unknown.values()),flush=True)
            lastprint=monotonic()
    passes+=1
print("FINAL: excluded cuts",sorted(dead),"models rejected by cut",sorted(models.items()),
      "distinct guarded paths",len(learned),"budget stops",sum(unknown.values()),
      "closest rejected repair (edits,A,D,cut)",best,"found",found,flush=True)
S.delete()
```
