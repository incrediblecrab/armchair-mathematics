```python
from itertools import combinations
from functools import cache
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF

start=monotonic()
V=range(40)
E=list(combinations(V,2))
T=[[0]*40 for _ in V]
for t,(i,j) in enumerate(E,1): T[i][j]=T[j][i]=t
L=(0,6,0,6,0,6,0,0)
U=(7,7,1,7,1,7,1,7)
def seed(i,j):
    a,r=divmod(i,8)
    b,s=divmod(j,8)
    if a==b: return False
    if (a,b)==(0,1): return L[r]<=s
    if (a,b) in ((1,2),(2,3)): return r<s
    if (a,b)==(3,4): return r<=U[s]
    if (a,b)==(0,4): return L[r]+2>U[s]
    return True
B={T[i][j] for i,j in E if seed(i,j)}
red=set(range(1,781))-B
mirror=[0]+[T[39-i][39-j] for i,j in E]
assert len(B)==507 and {mirror[t] for t in B}==B
def ep(vs):
    p=[vs[k//2] if not k%2 else vs[-1-k//2] for k in range(len(vs))]
    return tuple(T[x][y] for x,y in zip(p,p[1:]))
Q=(0,2,4,6,7,32,33,35,37,39)
common=set(ep(Q))&set(ep(Q[::-1]))
assert len(common)==5
S=Solver(name='cadical195')
cl=S.add_clause
top=780
def new():
    global top
    top+=1
    return top
def merge(a,b,cap):
    if len(a)==1: return b[:cap+1]
    if len(b)==1: return a[:cap+1]
    p,q=len(a)-1,len(b)-1
    r=min(p+q,cap)
    c=(0,)+tuple(new() for _ in range(r))
    for i in range(min(r,p)+1):
        for j in range(min(r-i,q)+1):
            k=i+j
            if k: cl(([-a[i]] if i else [])+([-b[j]] if j else [])+[c[k]])
            if k<r:
                cl(([a[i+1]] if i<p else [])+([b[j+1]] if j<q else [])+[-c[k+1]])
    return c
@cache
def tot(xs,cap):
    if len(xs)<=1: return (0,)+xs
    m=len(xs)//2
    return merge(tot(xs[:m],cap),tot(xs[m:],cap),cap)
def cnt(xs,cap=19): return tot(tuple(sorted(xs)),cap)
def ids(vs): return {T[i][j] for i,j in combinations(vs,2)}
left=ids(range(16)); right=ids(range(24,40))
middle=ids(range(8,32))
rect={T[i][j] for i in range(8,16) for j in range(24,32)}
tri=(B&middle)-rect
al=cnt(red&left); ar=cnt(red&right)
alr=merge(al,ar,19)
A=merge(alr,cnt(red-left-right),19)
am=cnt(red&middle); ax=cnt(red-middle)
dr=cnt(-t for t in rect); dc=cnt(-t for t in tri)
dm=merge(dr,dc,19)
D=merge(dm,cnt((-t for t in B-middle),30),30)
cl([-A[19]]); cl([-D[30]])
for k in range(1,20): cl([-dm[k],am[k]])
for k in range(12,30): cl([-D[k],A[k-11]])
cl(list(ep(Q))); cl(list(ep(Q[::-1])))
# Use only the independently logged cut-zero cap-17 and {0,39}
# exclusions, plus the 92 (m,d) boxes already closed in turn 11.
cl([A[18]])
cl([-T[0][39]])
maxd={1:0,2:1,3:2,4:3,5:4,6:5,7:6,8:8,9:9,10:9,11:10,12:10,13:9,14:8}
cl([am[1]]); cl([-am[15]])
for m,d in maxd.items(): cl([-am[m],am[m+1],-dr[d+1]])

two={(i,j):new() for i,j in E if j-i>=2}
for i,h,j in combinations(V,3):
    cl([-T[i][h],-T[h][j],two[i,j]])
    if h-i>=2 and j-h>=2: cl([-T[i][j],-two[i,h],-two[h,j]])
X,Y={},{}
for d in range(1,40):
    for i in range(40-d):
        j=i+d
        e=T[i][j]
        for k in range(2,min(9,d+1)+1):
            x=X[i,j,k]=new(); y=Y[i,j,k]=new()
            if d>=k:
                cl([-X[i,j-1,k],x]); cl([-Y[i+1,j,k],y])
            if k==2: cl([e,x]); cl([e,y])
            else: cl([e,-Y[i+1,j,k-1],x]); cl([e,-X[i,j-1,k-1],y])
        if d>=9: cl([e,-Y[i+1,j,9]]); cl([e,-X[i,j-1,9]])

# Exact local cost of deleting any subset of the seven vulnerable
# spokes from a Q vertex to the next block. Inside the 16-vertex
# projection ignore cycles and allow every other seed-blue edge to
# remain: this relaxes the repair problem, giving valid lower bounds.
qleft=Q[:5]
spokes={q:[T[q][b] for b in range(8,15)] for q in qleft}
fib={q:{} for q in qleft}
for vs in combinations(range(16),10):
    for order in (vs,vs[::-1]):
        p=ep(order)
        defect=set(p)&B
        assert defect
        for q in qleft:
            sp=spokes[q]
            if defect.issubset(sp):
                mask=sum(1<<sp.index(t) for t in defect)
                support=frozenset(set(p)-defect)
                fib[q].setdefault(mask,set()).add(support)
stats={}
for q in qleft:
    tab=[0]*128
    memo={}
    for mask in range(128):
        active=tuple(sorted(h for h in fib[q] if h&mask==h))
        if active not in memo:
            supports=set().union(*(fib[q][h] for h in active))
            if not supports: cost=0
            else:
                f=WCNF()
                for ss in supports: f.append(sorted(ss))
                for t in sorted(set().union(*supports)): f.append([-t],weight=1)
                with RC2(f,solver='g3') as rc:
                    assert rc.compute() is not None
                    cost=rc.cost
            memo[active]=cost
        cost=tab[mask]=memo[active]
        if cost and all(tab[mask^(1<<j)]<cost for j in range(7) if mask>>j&1):
            ss=[t for j,t in enumerate(spokes[q]) if mask>>j&1]
            cl(ss+[al[cost]])
            cl([mirror[t] for t in ss]+[ar[cost]])
    stats[q]=dict(sorted(Counter(tab).items()))
print("16-vertex local minimum-addition histograms by anchor:",stats,flush=True)

# If a cross-Q edge q--v is added, each interior center c must
# lose all left two-edge routes or all right two-edge routes.
# Six binary choices witness this disjunction. For a fixed choice,
# cost the necessary triangular deletions separately at every spoke:
# a kept spoke incurs the number of blocked centers beyond that spoke.
bar={}
cross={(q,v) for q in qleft for v in Q[5:]}
for q,v in sorted(cross):
    e=T[q][v]
    bits=[]
    for c in range(17,23):
        z=new(); bits.append(z)
        for b in range(8,16):
            if T[b][c] in B: cl([-e,-z,-T[q][b],-T[b][c]])
        for d in range(24,32):
            if T[c][d] in B: cl([-e,z,-T[v][d],-T[c][d]])
    bar[e]=bits
    # Conditional totalizer lower bound. Unlike summing per center,
    # these inputs share the same actual spoke and count distinct
    # middle triangle edges. Rows may be truncated at the known cap.
    for mask in range(64):
        g=new()
        cond=[z if mask>>h&1 else -z for h,z in enumerate(bits)]
        cl([-e,*[-t for t in cond],g])
        leftweights=[sum(1 for h,c in enumerate(range(17,23))
                         if mask>>h&1 and T[b][c] in B) for b in range(8,16)]
        rightweights=[sum(1 for h,c in enumerate(range(17,23))
                          if not(mask>>h&1) and T[c][d] in B) for d in range(24,32)]
        # For a selected mask, sort the kept spokes by weight. A
        # lower bound for k kept spokes is the sum of k smallest
        # weights; apply this to every positive-weight suffix.
        def profile(nodes,weights,anchor):
            res={0:[]}
            for w in sorted(set(weights)-{0}):
                rr=sorted((a,b) for a,b in zip(weights,nodes) if a>=w)
                cc=cnt((T[anchor][b] for _,b in rr),8)
                for k in range(1,len(cc)):
                    cost=sum(a for a,_ in rr[:k])
                    res.setdefault(cost,[]).append(cc[k])
            return res
        p=profile(range(8,16),leftweights,q)
        r=profile(range(24,32),rightweights,v)
        for a,ls in p.items():
            for b,rs in r.items():
                if not a+b: continue
                tail=[dc[a+b]] if a+b<=14 else []
                for x in set(ls) or {0}:
                    for y in set(rs) or {0}:
                        cl([-g]+([-x] if x else [])+([-y] if y else [])+tail)

# Every deleted long middle edge forces an addition on each
# consecutive nine-vertex red path that could extend it.
for i in range(8,24):
    vs=list(range(i,i+9))
    for order in (vs,vs[::-1]):
        x=order[0]
        p=ep(order)
        assert set(p)<=red
        for y in (range(x+9,40) if x==i else range(x-8)):
            cl([T[x][y],*p])

def cert(blue):
    @cache
    def walk(lo,hi,last,k,low):
        if not k: return 1
        if hi-lo+1<k: return 0
        if low:
            return sum(walk(x+1,hi,x,k-1,False) for x in range(lo,hi-k+2)
                       if last==-1 or T[x][last] not in blue)
        return sum(walk(lo,x-1,x,k-1,True) for x in range(lo+k-1,hi+1)
                   if last==-1 or T[last][x] not in blue)
    C=sum(all(t in blue for t in (T[i][j],T[j][k],T[k][h],T[h][l],T[i][l]))
          for i,j,k,h,l in combinations(V,5))
    return walk(0,39,-1,10,True),walk(0,39,-1,10,False),C
assert cert(B)==(1,1,0)

# Cases with no shared path edge must add (0,37) and (2,39)
# according to the supplied log. Do not assume that stronger fact:
# use all 16 pairs of nonshared path edges, modulo reflection.
P,R=set(ep(Q)),set(ep(Q[::-1]))
cs=[(t,) for t in sorted(common-{T[0][39]})]
for u in sorted(P-R):
    for v in sorted(R-P):
        a=tuple(sorted((u,v)))
        if a<=tuple(sorted(mirror[t] for t in a)): cs.append(a)
assert len(cs)==14
# Partition each necessary addition by its six barrier bits. Fixing
# an edge on the reflection axis complements and reverses the bits.
def reflmask(m): return sum((1-((m>>i)&1))<<(5-i) for i in range(6))
live={(j,h) for j,p in enumerate(cs) for h in range(64)
      if len(p)>1 or h<=reflmask(h)}
initial=len(live)
def assumptions(j,h):
    p=cs[j]; bits=bar[p[0]]
    return set(p)|{z if h>>i&1 else -z for i,z in enumerate(bits)}
cubes={(j,h):assumptions(j,h) for j,h in live}
S.set_phases([t if t in B else -t for t in range(1,781)])
print("cut zero; branches, barrier cubes, variables, clauses, setup seconds:",
      len(cs),initial,top,S.nof_clauses(),round(monotonic()-start,1),flush=True)
lap=0; found=False; lastp=monotonic()
while live and not found and monotonic()-start<275:
    jobs=[set()]+[set(p) for p in cs]
    # First query just two central barrier decisions. Their cores
    # cover many of the 64 masks if the other decisions are irrelevant.
    for j,p in enumerate(cs):
        for mask in range(4):
            zz=bar[p[0]][2:4]
            jobs.append(set(p)|{v if mask>>i&1 else -v for i,v in enumerate(zz)})
    jobs.extend(cubes[k] for k in sorted(live,key=lambda k:(
        abs(k[1].bit_count()-3),k[1],k[0])))
    for ass in jobs:
        if monotonic()-start>=275 or not live: break
        if not any(ass<=cubes[k] for k in live): continue
        S.conf_budget(min(10000,(600 if len(ass)<=2 else 180)*(1+lap)))
        ans=S.solve_limited(assumptions=sorted(ass))
        if ans is True:
            blue={v for v in S.get_model() if 1<=v<=780}
            counts=cert(blue)
            a,d=len(blue-B),len(B-blue)
            assert counts==(0,0,0) and a<=18 and d<=a+11
            print("CERTIFIED COUNTEREXAMPLE cut,A,D,(I,R,C)",0,a,d,counts,
                  "RELABELED BLUE EDGES",[E[t-1] for t in sorted(blue)],flush=True)
            found=True; break
        if ans is False:
            core=set(S.get_core() or [])
            assert core<=ass
            gone={k for k in live if core<=cubes[k]}
            cl([-t for t in core])
            live-=gone
        if monotonic()-lastp>40:
            print("barrier cubes excluded",initial-len(live),"/",initial,
                  "seconds",round(monotonic()-start,1),flush=True)
            lastp=monotonic()
    lap+=1
print("RESULT: original cut excluded",not live,"found",found,"barrier cubes excluded",
      initial-len(live),"/",initial,"remaining masks by required edge(s)",
      {str(tuple(E[t-1] for t in p)):hex(sum(1<<h for j,h in live if j==i))
       for i,p in enumerate(cs)},flush=True)
S.delete()
```
