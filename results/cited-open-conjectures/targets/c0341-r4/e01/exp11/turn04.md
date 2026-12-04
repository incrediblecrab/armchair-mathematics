```python
from itertools import product, combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4
import random,time
tic=time.monotonic()

def edges(h,n):
    for x,r in product(range(n),range(h)):
        yield x,r,'H'
        if r<h-1 and (r+x)%2==0: yield x,r,'V'

def ends(e,n):
    x,r,t=e
    return (x,r), ((x+1)%n,r) if t=='H' else (x,r+1)

def templates(h,p):
    E=[e for e in edges(h,p) if all(0<r<h-1 for x,r in ends(e,p))]
    def gen(i,S,used):
        if i==len(E):
            if S: yield tuple(S)
            return
        yield from gen(i+1,S,used)
        uv=set(ends(E[i],p))
        if not uv&used: yield from gen(i+1,S+[E[i]],used|uv)
    def canon(S):
        return min(tuple(sorted(((a*x+d+b*(h%2)-(a==-1 and t=='H'))%p,
                                 h-1-r-(t=='V') if b else r,t) for x,r,t in S))
                   for a,b,d in product((1,-1),(0,1),range(0,p,2)))
    return sorted({canon(S) for S in gen(0,[],set())})

def graph(h,p,S,m,L):
    n=p*m; G=nx.Graph(); matched={}
    selected={(x+i*p,r,t) for x,r,t in S for i in range(m)}
    for e in sorted(selected):
        for s,u in enumerate(ends(e,n)):
            assert u not in matched
            matched[u]=(e,s)
        for j in range(L+1):
            G.add_edge((*e,j,0),(*e,j,1))
            if j:
                for s in (0,1): G.add_edge((*e,j-1,s),(*e,j,s))
    def port(u,v):
        x,r=u; y,q=v
        if u not in matched: return (x,r,'U',0,0)
        e,s=matched[u]
        high=((y-x)%n==1 if e[2]=='V' else q>r if r!=q else (r+x)%2==1)
        return (*e,L*int(high),s)
    for e in edges(h,n):
        if e not in selected:
            u,v=ends(e,n); G.add_edge(port(u,v),port(v,u))
    return G

def checked(G,f,b):
    return (len(f)==len(G) and all(0<=f[v]<1<<(2*b+1) and f[v].bit_count()==b for v in G)
            and all(not (f[u]&f[v]) for u,v in G.edges))

# A link of an old ladder has rung pairs (A,B), (C,D). At a phase
# change, both ends of the top rail get X and both ends of the bottom
# rail get Y. Replace this one step by three, keeping the endpoints.
def bridge(A,B,C,D,b):
    old=(1<<(2*b+1))-1
    z=old^(A|C); t=old^(B|D)
    X=old+1; Y=2*X
    assert z.bit_count()==t.bit_count()==1
    for a,c in ((z,Y),(Y,z)):
        for e,f in ((t,X),(X,t)):
            seq=((A|X,B|Y),(C|a,D|e),(A|c,B|f),(C|X,D|Y))
            if (all(i.bit_count()==j.bit_count()==b+1 and not (i&j) for i,j in seq)
                and all(not ((i&u)|(j&v)) for (i,j),(u,v) in zip(seq,seq[1:]))):
                return seq
    raise AssertionError((A,B,C,D,b))

for b in range(1,11):
    A=(1<<b)-1; B=A<<b; spare=1<<(2*b)
    Cs=[B]+[(B^(1<<i))|spare for i in range(b,2*b)]
    Ds=[A]+[(A^(1<<i))|spare for i in range(b)]
    count=0
    for C,D in product(Cs,Ds):
        if not C&D: bridge(A,B,C,D,b); count+=1
    assert count==2*b+1
print("bridge: all old link types checked up to b=10",flush=True)

def lift(h,p,S,m,L,b,f):
    old=(1<<(2*b+1))-1; X=old+1; Y=2*X
    g={}
    for v,val in f.items():
        x,r,t,j,s=v
        if t=='U': g[v]=val|(X if (x+r)%2==0 else Y)
    for i,(x,r,t) in product(range(m),S):
        e=(i*p+x,r,t); flip=(x+r)%2
        # The link between rungs 0 and 1 is replaced. Interchange the
        # two rails in bridge() if the base vertex parity requires it.
        order=(flip,1-flip)
        seq=bridge(*(f[(*e,j,s)] for j in (0,1) for s in order),b)
        for j,pair in enumerate(seq):
            for s,val in zip(order,pair): g[(*e,j,s)]=val
        for j in range(2,L+1):
            for s in (0,1):
                g[(*e,j+2,s)]=f[(*e,j,s)]|(X if (flip+s+j-1)%2==0 else Y)
    assert checked(graph(h,p,S,m,L+2),g,b+1)
    return g

def joint(h,p,S,b,budget):
    blocks={m:graph(h,p,S,m,1) for m in (2,3)}
    def key(m,v): return (0 if v[0]<p else m,*v)
    H=nx.Graph()
    for m,G in blocks.items():
        H.add_edges_from((key(m,u),key(m,v)) for u,v in G.edges)
    q=2*b+1; ix={v:q*i+1 for i,v in enumerate(H)}
    with Glucose4() as sat:
        for v in H:
            pos=list(range(ix[v],ix[v]+q))
            for s in combinations(pos,q-b+1): sat.add_clause(list(s))
            for s in combinations(pos,b+1): sat.add_clause([-x for x in s])
        for u,v in H.edges:
            for j in range(q): sat.add_clause([-ix[u]-j,-ix[v]-j])
        u,v=next(iter(H.edges))
        for j in range(b):
            sat.add_clause([ix[u]+j]); sat.add_clause([ix[v]+b+j])
        sat.conf_budget(budget)
        res=sat.solve_limited()
        if res is not True: return res,None
        model=set(sat.get_model())
        f={v:sum(1<<j for j in range(q) if ix[v]+j in model) for v in H}
        assert checked(H,f,b)
    cells={}
    for m,G in blocks.items():
        cells[m]=[{(v[0]%p,*v[1:]):f[key(m,v)] for v in G if v[0]//p==i}
                  for i in range(m)]
    assert cells[2][0]==cells[3][0]
    return True,cells

def instantiate(h,p,S,b,cells,m):
    blocks=[3]*(m%2)+[2]*((m-3*(m%2))//2)
    seq=[a for z in blocks for a in cells[z]]
    G=graph(h,p,S,m,1)
    f={v:seq[v[0]//p][(v[0]%p,*v[1:])] for v in G}
    assert checked(G,f,b)
    return f

groups=[(4,2),(5,2),(6,2),(4,4),(5,4),(6,4)]
data={key:templates(*key) for key in groups}
for b,budget,cap,until in [(2,800,10000,172),(3,600,100,253)]:
    for h,p in groups:
        Ts=data[h,p]
        if len(Ts)>cap: Ts=random.Random(3107).sample(Ts,cap)
        stats=Counter(); fails=[]
        for j,S in enumerate(Ts):
            if time.monotonic()-tic>until: break
            res,cells=joint(h,p,S,b,budget)
            stats[str(res)]+=1
            if res is True:
                f=instantiate(h,p,S,b,cells,5)
                if j==0 or j%40==0:
                    for z in range(4): f=lift(h,p,S,5,1+2*z,b+z,f)
            elif len(fails)<2: fails.append(S)
            if j==0 and res is True and h==4 and p==2:
                print("sample b,h,p,S",b,h,p,S,
                      "orbit order",sorted(cells[2][0]),
                      "period color masks",[[[a[v] for v in sorted(a)] for a in cells[m]] for m in (2,3)],
                      flush=True)
        print("joint",b,(h,p),"total canonical",len(data[h,p]),dict(stats),
              "first non-success",fails,"elapsed",round(time.monotonic()-tic,1),flush=True)
        if time.monotonic()-tic>until: break
```
