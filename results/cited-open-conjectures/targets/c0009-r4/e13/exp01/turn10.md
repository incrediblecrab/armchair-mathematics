```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Joint projection of the two ends. Keep the 30 middle positions in their
# original order. A blue path through the core imposes inequalities between
# order statistics of the middle neighborhoods of its endpoints.
W=6
N=40
V=list(range(N-W,N))+list(range(W))
M=N-2*W
n=len(V)
S=Solver(name="g4")
top=0
def var():
    global top
    top+=1
    return top
def add(*a): S.add_clause(a)
def gate(a,b,disj):
    q=var()
    if disj: add(q,-a);add(q,-b);add(-q,a,b)
    else: add(-q,a);add(-q,b);add(q,-a,-b)
    return q
def total(A,cap):
    if len(A)<2: return A
    h=len(A)//2
    a,b=total(A[:h],cap),total(A[h:],cap)
    c=[var() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(min(len(b),len(c)-i)+1):
            t=i+j
            if t:
                add(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),c[t-1])
            if t<len(c):
                add(*([a[i]] if i<len(a) else []),*([b[j]] if j<len(b) else []),-c[t])
    return c

edges=list(combinations(range(n),2))
X={e:var() for e in edges}
def E(i,j): return X[min(i,j),max(i,j)]
ix={v:i for i,v in enumerate(V)}
d=[[var() for _ in range(8)] for _ in V]
for row in d:
    for a,b in zip(row,row[1:]): add(-b,a)
D=total(sum(d,[]),9)
score=[total(d[i]+[E(i,j) for j in range(n) if i!=j],25) for i in range(n)]
# Vertex i has exactly m_i=25-score_i blue contacts in the middle.
# Let A_i,B_i be its fifth first and fifth last such contacts, numbered
# 0,...,M-1. A_i<=z and B_i>=z are encoded by unary thresholds.
# m_i>=6 at W=6 for all admissible degree deficits.
A=[[var() for z in range(M)] for i in V]
B=[[var() for z in range(M)] for i in V]
def if_m(i,k):
    # Guard for implication when m_i>=k; None means antecedent impossible.
    t=26-k
    return None if t<=0 else ([] if t>len(score[i]) else [score[i][t-1]])
for i in range(n):
    aa,bb=A[i],B[i]
    for z in range(M-1):
        add(-aa[z],aa[z+1]);add(-bb[z+1],bb[z])
    add(aa[-1]);add(bb[0])
    add(-aa[3]);add(-bb[M-4])
    for m in range(5,26):
        g=if_m(i,m)
        if g is None: continue
        add(*g,aa[M-m+4]);add(*g,bb[m-5])
        # B-A >= m-9 whenever m>=9. If m=9 the two are identical.
        if m>=9:
            for z in range(M):
                t=z+m-9
                # A>=z implies B>=t.
                add(*g,*([aa[z-1]] if z else []),*([bb[t]] if t<M else []))

def prohibit(p,gap,i,j):
    # With a core blue path from i to j, forbid
    # B_i >= A_j + gap (middle is cyclically AFTER j and BEFORE i).
    for z in range(M-gap):
        add(-p,-A[j][z],-B[i][z+gap])

F={e:var() for e in edges}
P2={e:var() for e in edges}
for i,j in edges:
    mid=list(range(i+1,j))
    out=[z for z in range(n) if z<i or z>j]
    f,h=F[i,j],P2[i,j]
    for v in mid: add(-E(i,v),-E(v,j),h)
    for v,w in combinations(mid,2): add(-E(i,v),-E(v,w),-E(w,j),f)
    # For a two-edge path i-v-j, any blue edge from an early j-contact
    # to a later i-contact closes a five-cycle. Separated sets of five
    # early and five late contacts therefore force a red P10.
    prohibit(h,1,i,j)
    # For a single blue edge i-j, if nine middle vertices sit between
    # those two five-sets, each of the nine must be red-complete to one
    # of the five-sets (else a blue C5). Five choose the same side.
    prohibit(E(i,j),10,i,j)
    if mid:
        U=total([E(i,j)]*2+d[i]+d[j]+[E(a,z) for z in mid for a in (i,j)]
                +[gate(E(i,z),E(j,z),True) for z in out],10+n)
        add(-h,U[n]);add(-f,U[n+9])
        for z in out: add(-f,-E(i,z),-E(j,z))
        for z,w in combinations(out,2):
            add(-h,-E(i,z),-E(j,z),-E(i,w),-E(j,w),-E(z,w))

# More order-statistic information: partition the middle into three actual
# bands. Keep exact counts for each core row in every band, with NO imposed
# equality of colors within a band. A three-edge core path prohibits all
# common contacts; a two-edge path prohibits a blue edge crossing the two
# contact sets, hence they cannot both contain five in separated bands.
cuts=[0,9,19,M]
band=[]
for i in range(n):
    row=[]
    for a,b in zip(cuts,cuts[1:]):
        q=[var() for _ in range(b-a)]
        for x,y in zip(q,q[1:]): add(-y,x)
        row.append(q)
    band.append(row)
    u=total(sum(row,[])+d[i]+[E(i,j) for j in range(n) if i!=j],26)
    add(u[24]);add(-u[25])
    for k in (1,2):
        early=total(sum(row[:k],[]),5)
        late=total(sum(row[k:],[]),5)
        add(-early[4],A[i][cuts[k]-1]);add(early[4],-A[i][cuts[k]-1])
        add(-late[4],B[i][cuts[k]]);add(late[4],-B[i][cuts[k]])

for i,j in edges:
    common=[]
    for k,(a,b) in enumerate(zip(cuts,cuts[1:])):
        cap=b-a
        u=total(band[i][k]+band[j][k],2*cap)
        add(-F[i,j],-u[cap])
        common.extend(u[cap:])
    q=total(common,10)
    add(-P2[i,j],-q[9])

for p in combinations(range(n),5):
    add(*(-E(a,b) for a,b in zip(p,p[1:]+p[:1])))
def alt(p):
    t=list(p)
    return [t.pop(-1 if k%2 else 0) for k in range(len(p))]
for p in combinations(sorted(V),10):
    for sub in (p,p[::-1]):
        t=alt(sub)
        add(*(E(ix[a],ix[b]) for a,b in zip(t,t[1:])))

# A red cross-wing chain of length 8 ending in e has >=3 middle red
# neighbors at W=6. If it has >=5, a red pair or a blue K5 is inevitable.
# A length-7 chain is impossible at >=9 red middle neighbors (ordered
# red P3 in the required orientation or a blue independent five).
for k,lim in [(7,9),(8,5)]:
    for p in combinations(sorted(V),k):
        for sub in (p,p[::-1]):
            t=alt(sub)
            if any((a<W)==(b<W) for a,b in zip(t,t[1:])): continue
            g=[E(ix[a],ix[b]) for a,b in zip(t,t[1:])]
            # Middle red degree M-25+score.
            cut=lim-(M-25)
            if cut<=0: add(*g)
            else: add(*g,-score[ix[t[-1]]][cut-1])

# Both outer peeling starts. Unknown middle edges may absorb a peel
# after all earlier core candidates, but before all same-wing candidates.
holes=[]
for start in (0,1):
    live={tuple(sorted((V[i],V[j]))):-v for (i,j),v in X.items()}
    hh=[];lo,hi=0,39
    for turn in range(8):
        col=(start+turn)%2
        nxt={}
        for v in sorted(V):
            if (col and not lo<v<=hi) or (not col and not lo<=v<hi): continue
            group=sorted((e for e in live if e[col]==v),reverse=not col)
            middle=var() if (v>=N-W if col else v<W) else None
            seen=None
            for e in group:
                if not(e[0]<W and e[1]>=N-W) and middle is not None:
                    seen=middle if seen is None else gate(seen,middle,True)
                    middle=None
                q=live[e]
                if seen is None: seen=q
                else:
                    nxt[e]=gate(q,seen,False)
                    seen=gate(q,seen,True)
            if middle is not None: seen=middle if seen is None else gate(seen,middle,True)
            assert seen is not None
            hh.append(-seen)
        if col: lo+=1
        else: hi-=1
        live=nxt
    for t in live.values():add(-t)
    holes.append(total(hh,5))

ends=list(combinations(range(5),2))
side=[[E(ix[i],ix[j]) for i,j in ends],[E(ix[39-i],ix[39-j]) for i,j in ends]]
masks=[m for m in range(1024) if m.bit_count()<=4]
args=[{m:[v if (m>>k)&1 else -v for k,v in enumerate(vs)] for m in masks} for vs in side]
print("two-wing width,vars,clauses:",W,top,S.nof_clauses(),flush=True)
start=monotonic()
for s,h in [(0,0),(1,1),(2,2),(4,2),(3,2),(3,3),(4,3),(4,4),
            (1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]:
    ps=[(l,r) for l in masks for r in masks if l<=r and l.bit_count()+r.bit_count()==h]
    cnt=Counter(); ex=[]; op=[]
    for l,r in ps:
        if monotonic()-start>242:
            print("PARTIAL",s,h,len(ps),dict(cnt),"excluded",ex[:15],flush=True)
            raise SystemExit
        S.conf_budget(300)
        res=S.solve_limited(assumptions=[-D[8-2*s]]+[-u[s] for u in holes]+args[0][l]+args[1][r])
        cnt[{True:"projection-SAT",False:"excluded",None:"budget"}[res]]+=1
        if res is False: ex.append((l,r))
        else: op.append((l,r))
    print(s,h,len(ps),dict(cnt),"excluded",ex[:15],"open",op[:8],flush=True)
```
