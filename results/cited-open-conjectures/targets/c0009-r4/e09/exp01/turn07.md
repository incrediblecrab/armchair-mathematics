```python
from itertools import combinations
from random import Random
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# A nonempty peeling slot implies an endpoint path, not conversely.
# Check the actual implication round by round before using the bound.
def check_peeling():
    rng = Random(607)
    strict = 0
    for n in range(2,15):
        for _ in range(80):
            red = {(i,j) for i,j in combinations(range(n),2) if rng.getrandbits(1)}
            L,R = {},{}
            for d in range(n):
                for i in range(n-d):
                    j = i+d
                    if d:
                        e = (i,j) in red
                        L[i,j] = max(L[i,j-1],1+e*R[i+1,j])
                        R[i,j] = max(R[i+1,j],1+e*L[i,j-1])
                    else:
                        L[i,j] = R[i,j] = 1
            for flip in range(2):
                live = red.copy()
                count = 0
                for r in range(1,n):
                    slots = {}
                    left = (r+flip)%2
                    for i,j in live:
                        if left:
                            slots[i] = min(slots.get(i,n),j)
                        else:
                            slots[j] = max(slots.get(j,-1),i)
                    if left:
                        assert all(L[i,n-1]>=r+1 for i in slots)
                        count += sum(L[i,n-1]>=r+1 for i in range(n-r))
                        live.difference_update(slots.items())
                    else:
                        assert all(R[0,j]>=r+1 for j in slots)
                        count += sum(R[0,j]>=r+1 for j in range(r,n))
                        live.difference_update((i,j) for j,i in slots.items())
                assert not live and count>=len(red)
                strict += count>len(red)
    print("Peeling inequality validated; strict instances:",strict,flush=True)
check_peeling()

N=40
V=range(N)
start=monotonic()
cnf=[]
top=0
def var():
    global top
    top+=1
    return top
def atmost(xs,k):
    global top
    if len(xs)>k:
        c=CardEnc.atmost(xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=c.nv
        cnf.extend(c.clauses)
def exact(xs,k):
    atmost(xs,k)
    atmost([-z for z in xs],len(xs)-k)

E=[[0]*N for _ in V]
for i,j in combinations(V,2):
    E[i][j]=E[j][i]=var()

L,R={},{}
for l in range(2,11):
    for d in range(l-1,N):
        for i in range(N-d):
            j=i+d
            for A,B,small,inner in ((L,R,(i,j-1),(i+1,j)),(R,L,(i+1,j),(i,j-1))):
                head=[] if l==10 else [var()]
                prev=[] if l==2 else [B[l-1,*inner]]
                cnf.append([E[i][j]]+[-p for p in prev]+head)
                if head:
                    z=A[l,i,j]=head[0]
                    s=[A[l,*small]] if (l,*small) in A else []
                    if s: cnf.append([-s[0],z])
                    cnf.append([-z,-E[i][j]]+s)
                    if prev: cnf.append([-z,prev[0]]+s)

# At least 280 red edges. The shortest-edge peeling removes every red
# edge within eight rounds, each at a distinct nonempty slot. There are
# 284 potentially nonempty slots, so at most four lack the necessary path.
for flip in range(2):
    missing=[]
    for r in range(1,9):
        if (r+flip)%2:
            missing.extend(-L[r+1,i,N-1] for i in range(N-r))
        else:
            missing.extend(-R[r+1,0,j] for j in range(r,N))
    assert len(missing)==284
    atmost(missing,4)

two={}
for i in V:
    for j in range(i+2,N):
        z=two[i,j]=var()
        for h in range(i+1,j):
            cnf.append([-E[i][h],-E[h][j],z])
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1):
            cnf.append([-E[i][j],-two[i,h],-two[h,j]])

# Exact red-degree thresholds. All vertices have red degree >=14;
# the 284-edge upper bound gives sum(deg_red-14)<=8.
def thresholds(xs,cap):
    yes=var()
    cnf.append([yes])
    row=[yes]+[-yes]*cap
    hist=[row]
    for i,x in enumerate(xs):
        new=[yes]
        for t in range(1,cap+1):
            if t>i+1:
                new.append(-yes)
                continue
            z=var()
            a,b=row[t],row[t-1]
            cnf.extend(([-a,z],[-b,-x,z],[-z,a,b],[-z,a,x]))
            new.append(z)
        row=new
        hist.append(row)
    return hist

excess=[]
degree25=[]
for i in V:
    T=thresholds([-E[i][j] for j in V if i!=j],23)[-1]
    cnf.extend(([T[14]],[-T[23]]))
    degree25.append(-T[15])
    excess.extend(T[15:23])
atmost(excess,8)

Q,S=[[var() for _ in V] for _ in range(2)]
anchor=[var() for _ in V]
exact(anchor,1)
for i in V:
    cnf.extend(([-anchor[i],Q[i]],[-anchor[i],degree25[i]],[-Q[i],-S[i]]))
    for j in V:
        if i!=j: cnf.append([-anchor[i],-S[j],E[i][j]])

p=(0,9,1,8,2,7,3,6,4,5)
for G in (Q,S):
    T=thresholds(G,10)
    cnf.extend(([T[N][9]],[-T[N][10]]))
    for i,j in combinations(V,2):
        cnf.append([-G[i],-G[j],-E[i][j]])
    edge=[[var() for t in range(9)] for x in V]
    for i in V:
        for t in range(max(0,i-(N-9)),min(i,8)+1):
            guard=[-G[i],-T[i][t],T[i][t+1]]
            for x in V:
                if x!=i:
                    cnf.append(guard+[-edge[x][t],E[x][i]])
                    cnf.append(guard+[edge[x][t],-E[x][i]])
    for x in V:
        for t in range(10):
            guard=[G[x],-T[x][t],T[x][t+1]]
            for o in (p,tuple(9-i for i in p)):
                h=o.index(t)
                partners=[o[a] for a in (h-1,h+1) if 0<=a<10]
                cnf.append(guard+[edge[x][v-(v>t)] for v in partners])

def verify(model):
    pos=set(v for v in model if v>0)
    B=[[i!=j and E[i][j] in pos for j in V] for i in V]
    D=[[int(i!=j and not B[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        D=[[sum(D[j][h] for h in range(min(i,j)+1,max(i,j)))
            if i!=j and not B[i][j] else 0 for j in V] for i in V]
    I=sum(D[i][j] for i,j in combinations(V,2))
    Rn=sum(D[j][i] for i,j in combinations(V,2))
    C=sum(B[a][b] and B[b][c] and B[c][d] and B[d][e] and B[e][a]
          for a,b,c,d,e in combinations(V,5))
    print("CANDIDATE blue upper-triangle absolute-index masks",
          [sum(1<<j for j in range(i+1,N) if B[i][j]) for i in V],
          "Q,S,anchor",[[i for i in V if g[i] in pos] for g in (Q,S,anchor)],
          "degrees",[sum(row) for row in B],"I,R,C",I,Rn,C,flush=True)
    assert (I,Rn,C)==(0,0,0)

print("Degree-25 two-clique SAT:",top,"variables",len(cnf),"clauses",flush=True)
def attempt(s,ass,sec):
    timer=Timer(sec,s.interrupt)
    timer.start()
    try:
        ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    if ans:
        verify(s.get_model())
        raise SystemExit
    return ans

with Solver(name="g4",bootstrap_with=cnf) as s:
    if attempt(s,[],4) is False:
        print("Entire maximum-degree-25 branch UNSAT")
    else:
        excluded=[]
        unknown=[]
        for w in (18,19,20,22,25,29,34):
            for u in range((N-w)//2+1):
                if monotonic()-start>215: break
                v=u+w
                if any(a<=u and v<=b for a,b in excluded): continue
                ass=[-g[i] for i in V if not u<=i<v for g in (Q,S)]
                # At width 18 the two disjoint cliques fill the window.
                # Make this explicit without choosing their interleaving.
                if w==18:
                    selector=var()
                    for i in range(u,v): s.add_clause([-selector,Q[i],S[i]])
                    ass.append(selector)
                ans=attempt(s,ass,3.0)
                if ans is False: excluded.extend(((u,v),(N-v,N-u)))
                else: unknown.append((u,v))
                print("union window",u,v,"UNSAT" if ans is False else "UNKNOWN",flush=True)
        maximal=sorted({(u,v) for u,v in excluded
                        if not any((a,b)!=(u,v) and a<=u and v<=b for a,b in excluded)})
        print("Maximal excluded half-open union windows, including reflections:",maximal,flush=True)
        print("Unresolved tested union windows:",
              [(u,v) for u,v in unknown if not any(a<=u and v<=b for a,b in maximal)],flush=True)

        # Secondary split: fixed contiguous clique positions, gaps unrestricted
        # in color. Q is left of S without loss by reflection, not label swap.
        done=[]; unresolved=[]
        for distance in (31,9,30,10,29,11,28,12,27,13,26,14,25,15,24,16,23,17,22,18,21,19,20):
            for u in range(N-8-distance):
                if monotonic()-start>272: break
                v=u+distance
                if any(a<=u and v+9<=b for a,b in maximal): continue
                aq=set(range(u,u+9)); bs=set(range(v,v+9))
                ass=[Q[i] if i in aq else -Q[i] for i in V]+[S[i] if i in bs else -S[i] for i in V]
                ans=attempt(s,ass,0.8)
                (done if ans is False else unresolved).append((u,v))
        print("Fixed contiguous (Q start,S start) additionally UNSAT:",done)
        print("Fixed contiguous tested but UNKNOWN:",unresolved)
```
