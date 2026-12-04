```python
from itertools import combinations
from hashlib import sha256
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Put the exhaustive seed disjunction inside the CNF, so that one
# assumption-free refutation covers both profiles and every split.
start = monotonic()
G = nx.from_graph6_bytes(b"GhI[aS")
T = [0]*5 + [1]*5 + [2]*5 + [3]*5 + [8]*8 + [4]*2 + [7]*2
I = {c:[i for i,t in enumerate(T) if t==c] for c in set(T)}
nv = 1
cnf = [[1]]
def new():
    global nv
    nv += 1
    return nv
def add(*xs):
    if 1 in xs: return
    q = tuple(dict.fromkeys(x for x in xs if x != -1))
    if not any(-x in q for x in q): cnf.append(q)

f = {i:new() for i in I[8]}
for s in combinations(f.values(),6): add(*s)  # at least three 5s
for s in combinations(f.values(),5): add(*(-x for x in s))
def red(i,j):
    a,b=T[i],T[j]
    if b==8 and a!=8: return red(j,i)
    if a==8:
        if b==4: return -f[i]
        if b==7: return f[i]
        a=5
        if b==8: b=5
    return -1 if G.has_edge(a,b) else 1

O={}
for u,v in combinations(range(32),2):
    O[u,v]=1 if T[u]==T[v] else new()
    O[v,u]=-O[u,v]
for u,v,z in combinations(range(32),3):
    add(-O[u,v],-O[v,z],O[u,z])
    add(O[u,v],O[v,z],-O[u,z])

Q={}
for i in range(32):
    for j in range(32):
        if i==j or red(i,j)==-1: continue
        Q[i,j,2]=red(i,j)
        for t in range(3,14):
            Q[i,j,t]=new()
            add(-Q[i,j,t],Q[i,j,t-1])
        Q[i,j,14]=-1
for i,j in combinations(range(32),2):
    if red(i,j)==-1: continue
    for u,v in ((i,j),(j,i)):
        for t in range(4,14):
            add(-Q[u,v,t],Q[v,u,t-1])
    for h in range(32):
        if h in (i,j) or red(i,h)==red(j,h)==-1: continue
        a,b=O[i,h],O[h,j]
        if a==-b: continue
        if a==b: inside=1
        elif abs(a)==1 or abs(b)==1: inside=a*b
        else:
            inside=new()
            add(-a,-b,inside); add(a,b,inside)
        if red(i,j)==1: g=inside
        elif inside==1: g=red(i,j)
        else:
            g=new()
            add(-inside,-red(i,j),g)
        for u,v in ((i,j),(j,i)):
            if red(u,h)==-1: continue
            for t in range(2,14):
                add(-g,-Q[u,h,t],Q[v,u,t+1])
                if t>=3: add(-g,-Q[u,h,t],Q[u,v,t])

for A in I.values():
    for a,b in combinations(range(len(A)),2):
        for u,v in ((A[a],A[b]),(A[b],A[a])):
            add(Q[u,v,b-a+1])

# A and B are two internally ordered chains whose union is a red clique.
# Every certified interval contains the indicated contiguous piece of
# each chain, regardless of how those pieces interleave.
def clique_bound(u,v,t,*conditions):
    assert red(u,v)==1 and 2<=t<=13
    for i,j in ((u,v),(v,u)):
        add(*(-x for x in conditions),Q[i,j,t])
for c,d in combinations(I,2):
    if any(red(i,j)!=1 for i in I[c] for j in I[d]): continue
    for A,B in ((I[c],I[d]),(I[d],I[c])):
        for a,b in combinations(range(len(A)),2):
            for h in range(len(B)):
                for k in range(h,len(B)):
                    clique_bound(A[a],A[b],b-a+1+k-h+1,O[A[a],B[h]],O[B[k],A[b]])
        for a in range(len(A)):
            for k in range(len(B)):
                for b in range(a,len(A)):
                    for h in range(k+1):
                        clique_bound(A[a],B[k],b-a+1+k-h+1,O[A[b],B[k]],O[A[a],B[h]])

selectors=[]
for ones in combinations(range(13),5):
    s=''.join('1' if j in ones else 'X' for j in range(13))
    if s>s[::-1]: continue
    a,b=iter(I[1]),iter(I[8])
    q=[next(a) if c=='1' else next(b) for c in s]
    g=new();selectors.append(g)
    for u,v in zip(q,q[1:]): add(-g,O[u,v])
    for i,j in combinations(range(13),2):
        add(-g,Q[q[i],q[j],j-i+1]);add(-g,Q[q[j],q[i],j-i+1])
assert len(selectors)==651
add(*selectors)
print("joint formula:",nv,"variables",len(cnf),"clauses",len(selectors),"splits",flush=True)

def certificate(w):
    n=len(w)
    blue=lambda a,b:G.has_edge(w[a],w[b])
    l=[[1]*n for _ in w]; r=[[1]*n for _ in w]
    for d in range(1,n):
        for i in range(n-d):
            j=i+d
            l[i][j]=max((1+r[i+1][h] for h in range(i+1,j+1) if not blue(i,h)),default=1)
            r[i][j]=max((1+l[h][j-1] for h in range(i,j) if not blue(h,j)),default=1)
    return max(map(max,l)),max(map(max,r)),sum(blue(i,j) and blue(i,k) and blue(j,k)
                                               for i,j,k in combinations(range(n),3))

with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as sol:
    timer=Timer(125,sol.interrupt);timer.start()
    try: result=sol.solve_limited(expect_interrupt=True)
    finally: timer.cancel();timer.join()
    print("unconditional status",result,"conflicts",sol.accum_stats()['conflicts'],
          "seconds",round(monotonic()-start,1),flush=True)
    if result is True:
        pos=set(x for x in sol.get_model() if x>0)
        val=lambda x:x in pos if x>0 else -x not in pos
        order=sorted(range(32),key=lambda j:sum(val(O[i,j]) for i in range(32) if i!=j))
        w=[T[i] if T[i]!=8 else 5 if val(f[i]) else 6 for i in order]
        rr=certificate(w)
        print("WITNESS",''.join(map(str,w)),"least/greatest red maxima, blue triangles /4960",rr)
        assert [w.count(i) for i in range(8)] in ([5,5,5,5,2,k,8-k,2] for k in (3,4))
        assert max(rr[:2])<=13 and rr[2]==0
    proof=sol.get_proof() if result is False else None

if proof is not None:
    h=sha256(); count=0; verified=False
    print("proof lines",len(proof),flush=True)
    with Solver(name='m22',bootstrap_with=cnf) as ck:
        del cnf
        for line in proof:
            if line.startswith('d'): continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if ck.propagate(assumptions=[-x for x in c])[0]:
                print("not verified: non-RUP addition",count+1,c[:16]);break
            count+=1
            h.update((' '.join(map(str,row))+'\n').encode())
            if not c or ck.add_clause(c,no_return=False) is False:
                verified=True;break
            if count%2048==0 and monotonic()-start>267:
                print("checker cutoff");break
        else:
            verified=not ck.propagate()[0]
    print("joint root contradiction verified by RUP:",verified,"checked additions",count,
          "addition-prefix SHA256",h.hexdigest(),flush=True)
```
