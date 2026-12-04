```python
from pathlib import Path
from time import monotonic

# Execute the source directly; the runner's script directory need not be its cwd.
p = Path("rootflip_k5_experiment.py")
if p.is_file():
    exec(compile(p.read_text(), str(p), "exec"))
    print("Recovered turn-1 definitions.", flush=True)
else:
    src = r'''
from collections import defaultdict, Counter, deque
from itertools import combinations
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

def control():
    F=[]; n=4
    for w in (0,1):
        x=w+2
        a,b,y,c,d,z=range(n,n+6); n+=6
        A=[a,*range(n,n+10),b]; n+=10
        B=[c,*range(n,n+10),d]; n+=10
        Z=[z,*range(n,n+6),w]; n+=6
        F.extend([[x]+A,[y]+A,[y]+B,[z]+B,
                  [x,a,y,c]+Z+[(w+1)%4],[x,b,y,d]+Z+[(w-1)%4]])
    return F
H=control()

def edges(F):
    E=defaultdict(list)
    for f,C in enumerate(F):
        for i,u in enumerate(C):
            v=C[(i+1)%13]
            E[min(u,v),max(u,v)].append((f,i,u<v))
    assert all(len(q)==2 for q in E.values())
    return E

def double(f,g,s,t):
    D={u:H[f][(s+t*i)%13] for i,u in enumerate(H[g])}
    D.update((v,68+i) for i,v in enumerate(sorted(set(range(68))-D.keys())))
    return [c[:] for i,c in enumerate(H) if i!=f]+[[D[v] for v in c] for i,c in enumerate(H) if i!=g]

def parity(F):
    E=edges(F); G=nx.Graph()
    for u,v in E:
        G.add_edges_from([(2*u,2*v+1),(2*u+1,2*v)])
    return min(nx.shortest_path_length(G,2*v,2*v+1) for v in set().union(*F))

def alpha(F):
    E=edges(F); N=[0]*(1+max(max(e) for e in E))
    for u,v in E:
        N[u]|=1<<v; N[v]|=1<<u
    @lru_cache(None)
    def go(S):
        if not S:return 0
        T=S; h=-1
        while T:
            b=T&-T; T-=b; i=b.bit_length()-1; q=S&N[i]; d=q.bit_count()
            if d<=1:return 1+go(S^b^q)
            if d>h:h=d; a=b; A=q
        return max(go(S^a),1+go(S^a^A))
    ans=go(sum(1<<v for v in range(len(N)) if N[v]))
    go.cache_clear()
    return ans

def flips(F,whole=False):
    E=edges(F); G=nx.Graph(); G.add_edges_from(E)
    for f,g in sorted({tuple(sorted((p[0][0],p[1][0]))) for p in E.values()}):
        C,B=F[f],F[g]
        ce={tuple(sorted(e)) for e in zip(C,C[1:]+C[:1])}
        be={tuple(sorted(e)) for e in zip(B,B[1:]+B[:1])}
        shared=ce&be; L=len(shared)
        if not L or (not whole and L!=1):continue
        P=nx.Graph(); P.add_edges_from(shared)
        ends=sorted(v for v in P if P.degree(v)==1)
        if len(ends)!=2 or not nx.is_connected(P):continue
        a,b=ends; path=nx.shortest_path(P,a,b)
        rim=nx.Graph(); rim.add_edges_from(ce^be)
        if not nx.is_connected(rim) or any(rim.degree(v)!=2 for v in rim):continue
        ring=[a]; prev=None
        while len(ring)<len(rim):
            u=ring[-1]; v=next(v for v in sorted(rim[u]) if v!=prev and v!=a)
            prev=u;ring.append(v)
        h=13-L
        if len(ring)!=2*h or ring[h]!=b:continue
        rest=G.copy();rest.remove_edges_from(shared)
        for j in range(1,h):
            u,v=ring[j],ring[j+h]
            if L==1 and rest.has_edge(u,v):continue
            R=ring[j:]+ring[:j]; mid=path[1:-1]
            new=[c for i,c in enumerate(F) if i not in (f,g)]+[R[:h+1]+mid,R[h:]+[R[0]]+mid[::-1]]
            q=deque([(u,0)]); seen={(u,0)}; good=True
            while q:
                p,d=q.popleft()
                if d+L>=13:break
                if p==v and (d+L)%2:good=False;break
                for n in rest[p]:
                    key=n,(d+1)%2
                    if key not in seen:seen.add(key);q.append((n,d+1))
            if good:yield (f,g,L,j),new

def cycle_screen(F):
    E=edges(F); m=len(F); cnf=[[1]]
    X=lambda f,i:1+m+13*f+i
    for f in range(m):
        xs=[X(f,i) for i in range(13)]
        cnf.append(xs)
        cnf.extend([-u,-v] for u,v in combinations(xs,2))
    for (f,i,d),(g,j,e) in E.values():
        vs=[1+f,X(f,i),1+g,X(g,j)]
        for k in range(16):
            if k.bit_count()%2 != (d!=e):
                cnf.append([-v if k>>l&1 else v for l,v in enumerate(vs)])
    unseen={(f,i) for f in range(m) for i in range(13)}
    failures=[]; ns=0
    with Solver(name='g4',bootstrap_with=cnf) as S:
        while unseen:
            f,i=min(unseen)
            if not S.solve(assumptions=[-X(f,(i+j)%13) for j in range(5)]):
                failures.append((f,i)); unseen.remove((f,i));continue
            M=S.get_model(); ns+=1; L={}
            for g,C in enumerate(F):
                t=next(j for j in range(13) if M[X(g,j)-1]>0)
                for j,u in enumerate(C):
                    v=C[(j+1)%13]
                    step=1 if (M[g]>0) != (j==t) else -1
                    if (u,v) in L:assert L[u,v]==step
                    L[u,v]=step;L[v,u]=-step
                for j in range(13):
                    if (t-j)%13>=5:unseen.discard((g,j))
            val={F[0][0]:0}; Q=list(val); G=defaultdict(list)
            for u,v in L:G[u].append(v)
            for u in Q:
                for v in G[u]:
                    a=(val[u]+L[u,v])%11
                    if v in val:assert val[v]==a
                    else:val[v]=a;Q.append(v)
            assert len(val)==len(G)
    return failures,ns
'''
    p.write_text(src)
    exec(compile(src, str(p), "exec"))
    print("Rebuilt turn-1 definitions.", flush=True)

start=monotonic()
print("control",len(edges(H)),alpha(H),parity(H),flush=True)
def first_seed():
    for f in range(12):
        for g in range(12):
            for s in range(13):
                F=double(f,g,s,1)
                if alpha(F)==56:return (f,g,s,1),F
seed,F=first_seed()
print("seed",seed,len(edges(F)),parity(F),flush=True)
hist=Counter(); worst=None; successful_example=None
for desc,P in flips(F,whole=True):
    failures,n=cycle_screen(P)
    hist[(desc[2],len(failures))]+=1
    if worst is None or len(failures)>len(worst[-1]):
        worst=(desc,n,failures)
    if successful_example is None and len(failures)<13*len(P):
        bad=set(failures)
        f,i=next((f,i) for f in range(len(P)) for i in range(13) if (f,i) not in bad)
        u,v=P[f][i],P[f][(i+5)%13]
        G=nx.Graph(); G.add_edges_from(edges(P))
        T=nx.Graph()
        for a,b in combinations(range(4),2):
            D={x:(a,b,x) for x in G}
            D[u]=a;D[v]=b
            T.add_edges_from((D[x],D[y]) for x,y in G.edges)
        lift=nx.Graph()
        for x,y in T.edges:
            lift.add_edges_from([((x,0),(y,1)),((x,1),(y,0))])
        og=min(nx.shortest_path_length(lift,(x,0),(x,1)) for x in T)
        successful_example=(desc,(f,i),(u,v),len(T),T.number_of_edges(),
                            nx.number_of_selfloops(T),nx.check_planarity(T)[0],og)
print("histogram (shared path length, roots not settled by cycle maps)",sorted(hist.items()))
print("worst",worst[:2],"unresolved",len(worst[2]),"first 24",worst[2][:24])
print("verified assembly",successful_example,"seconds",round(monotonic()-start,2))
```
