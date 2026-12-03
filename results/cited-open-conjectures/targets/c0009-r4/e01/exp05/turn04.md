```python
import itertools, time, threading
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = time.monotonic()
profiles = [
[(0,4),(30,3),(29,2),(27,2),(23,1),(9,2),(17,2),(6,4)],
[(0,4),(30,3),(29,2),(27,2),(23,1),(9,3),(17,1),(6,4)],
[(0,4),(30,3),(29,3),(27,1),(23,1),(5,4),(10,2),(18,2)],
[(0,4),(30,3),(29,3),(27,1),(23,1),(5,4),(10,3),(18,1)],
[(0,4),(30,4),(29,2),(27,2),(9,2),(17,2),(6,4)],
[(0,4),(30,4),(29,3),(27,1),(9,2),(17,2),(6,4)],
[(0,4),(30,4),(29,3),(27,1),(9,3),(17,1),(6,3),(18,1)],
[(0,4),(30,4),(29,3),(27,1),(9,3),(17,1),(6,4)],
[(0,4),(30,4),(29,4),(5,3),(9,1),(10,1),(18,3)],
[(0,4),(30,4),(29,4),(5,3),(9,1),(10,2),(18,2)],
[(0,4),(30,4),(29,4),(5,4),(10,2),(18,2)],
[(0,4),(30,4),(29,4),(5,4),(10,3),(18,1)],
[(0,4),(30,4),(29,4),(5,4),(10,4)]]
def isblue(x,y): return (x^y).bit_count()==4

# Map each whole label class to a class of a balanced blue C5 blow-up.
# Such a map only adds blue edges after bijecting the individual tokens.
def c5map(P):
    m=sum(w for _,w in P)//5
    k=len(P); col=[-1]*k; left=[m]*5
    def rec(i):
        if i==k: return tuple(col)
        x,w=P[i]
        for j in (range(1) if i==0 else range(5)):
            if left[j]<w or any(isblue(x,P[h][0]) and (j-col[h])%5 not in (1,4) for h in range(i)):
                continue
            col[i]=j; left[j]-=w
            r=rec(i+1)
            if r is not None: return r
            left[j]+=w
        return None
    return rec(0)

maps=[c5map(P) for P in profiles]
print("profiles mapping to balanced pentagon (0-based):", [i for i,f in enumerate(maps) if f],flush=True)
for i,f in enumerate(maps):
    if f:
        assert all(sum(w for (_,w),c in zip(profiles[i],f) if c==j)==4 for j in range(5))

def dp(w):
    n=len(w); a=[1]*n; L=1
    for j in range(1,n):
        b=1
        for i in range(j-1,-1,-1):
            old=a[i]
            if not isblue(w[i],w[j]):
                a[i],b=max(old,1+b),max(b,1+old)
            L=max(L,a[i],b)
    return L

def run(P,L,secs):
    end=time.monotonic()+secs
    w=[x for x,t in P for _ in range(t)]
    n=len(w); ip=IDPool()
    ids=[list(i for i,v in enumerate(w) if v==x) for x,t in P]
    clauses=[]
    def o(i,j):
        assert i!=j
        return ip.id(('o',i,j)) if i<j else -ip.id(('o',j,i))
    for i,j,k in itertools.combinations(range(n),3):
        clauses.extend(([-o(i,j),-o(j,k),o(i,k)],[o(i,j),o(j,k),-o(i,k)]))
    for G in ids:
        for i,j in zip(G,G[1:]): clauses.append([o(i,j)])
    # Reflection interchanges the first and last copy of every label.
    clauses.append([-o(ids[0][0],ids[1][0]),-o(ids[1][-1],ids[0][-1])] if False else
                   [o(ids[0][0],ids[1][0]),o(ids[0][-1],ids[1][-1])])
    # The preceding pair of comparisons is not complementary under reflection
    # when one class encloses the other. Use the always-valid comparison of
    # two middle copies only for odd/odd. Otherwise omit reversal breaking.
    clauses.pop()
    odd=[g for g in ids if len(g)%2]
    if len(odd)>=2: clauses.append([o(odd[0][len(odd[0])//2],odd[1][len(odd[1])//2])])

    nq=0
    for mask in range(1,1<<len(P)):
        c=[i for i in range(len(P)) if mask>>i&1]
        Q=[u for i in c for u in ids[i]]
        if len(Q)!=L or any(isblue(P[i][0],P[j][0]) for i,j in itertools.combinations(c,2)):
            continue
        nq+=1
        slot={(u,h):ip.id(('slot',mask,u,h)) for u in Q for h in range(L)}
        for arr in ([[slot[u,h] for h in range(L)] for u in Q]+
                    [[slot[u,h] for u in Q] for h in range(L)]):
            clauses.append(arr)
            clauses.extend([-s,-t] for s,t in itertools.combinations(arr,2))
        for u,v in itertools.combinations(Q,2):
            for h in range(L):
                for k in range(h+1,L):
                    clauses.extend(([-slot[u,h],-slot[v,k],o(u,v)],[-slot[v,h],-slot[u,k],o(v,u)]))
        for x in set(range(n))-set(Q):
            blue=[u for u in Q if isblue(w[x],w[u])]
            # g[h] means at least h+1 clique tokens precede x.
            g=[ip.id(('gap',mask,x,h)) for h in range(L)]
            for h in range(L):
                for u in Q:
                    clauses.extend(([-slot[u,h],-g[h],o(u,x)],[-slot[u,h],g[h],-o(u,x)]))
            for t in range(L+1):
                off=([-g[t-1]] if t else [])+([g[t]] if t<L else [])
                for sums in ((L,L+1),(L-1,L)):
                    good=[slot[u,h] for u in blue for h in range(L)
                          if t+h+int(h>=t) in sums]
                    clauses.append(off+good)
    # Exact position-based path DP in the same SAT instance. A variable
    # for endpoints/length can only be forced true by an actual witness
    # in the least model; forbidding the target rules out either orientation.
    pos=[[ip.id(('p',i,u)) for u in range(n)] for i in range(n)]
    for arr in pos+list(map(list,zip(*pos))):
        clauses.extend(CardEnc.equals(arr,1,vpool=ip,encoding=EncType.seqcounter).clauses)
    # Link absolute positions to token comparisons via cumulative positions.
    for i in range(n-1):
        for u in range(n):
            cur=ip.id(('le',i,u))
            prev=ip.id(('le',i-1,u)) if i else None
            clauses.extend([[-pos[i][u],cur],[-cur,pos[i][u]]+([prev] if i else [])])
            if i: clauses.append([-prev,cur])
            for v in range(n):
                if u!=v:
                    clauses.append([-pos[i+1][v],-cur,o(u,v)])
    label=[[ip.id(('label',i,h)) for h in range(len(P))] for i in range(n)]
    for i in range(n):
        for h,G in enumerate(ids):
            clauses.extend([[-pos[i][u],label[i][h]] for u in G])
            clauses.append([-label[i][h]]+[pos[i][u] for u in G])
    def D(side,i,j,d): return ip.id(('dp',side,i,j,d))
    for size in range(2,n+1):
        for i in range(n-size+1):
            j=i+size-1; r=ip.id(('red',i,j))
            for h,(x,_) in enumerate(P):
                clauses.append([-label[i][h],r]+[label[j][s] for s,(y,_) in enumerate(P) if isblue(x,y)])
            for d in range(2,min(size,L+1)+1):
                for side in (0,1):
                    a,b=(i,j-1) if side==0 else (i+1,j)
                    c,e=(i+1,j) if side==0 else (i,j-1)
                    z=D(side,i,j,d)
                    if d<size: clauses.append([-D(side,a,b,d),z])
                    clauses.append([-r,z]+([-D(1-side,c,e,d-1)] if d>2 else []))
                    if d==L+1: clauses.append([-z])
    with Solver(name='cadical195',bootstrap_with=clauses) as s:
        conflicts=0; result=None; order=None
        while result is None and time.monotonic()<end:
            s.conf_budget(3000)
            result=s.solve_limited()
            conflicts=s.accum_stats()['conflicts']
        if result is True:
            model=set(s.get_model())
            order=[next(w[u] for u in range(n) if pos[i][u] in model) for i in range(n)]
            assert dp(order)<=L
    return result,order,nq,conflicts

# Start with the graph potentially covering all thirteen profiles.
queue=[12]+[i for i,f in enumerate(maps) if f is None]
status={}
for j,i in enumerate(queue):
    rem=245-(time.monotonic()-start)
    if rem<=1: break
    secs=rem if len(queue)==1 else (min(95,rem*.53) if j==0 else rem/(len(queue)-j))
    ans,w,q,c=run(profiles[i],8,secs)
    status[i]=ans
    print("profile",i,"SAT",ans,"saturated cliques",q,"conflicts",c,"elapsed",round(time.monotonic()-start,1),flush=True)
    if w:
        print("COUNTEREXAMPLE",w,"L",dp(w),"margin",41-5*dp(w),flush=True)
        break
print("20-token profile orbits excluded:",
      sum(status.get(i) is False or (maps[i] is not None and status.get(12) is False) for i in range(13)),flush=True)
```
