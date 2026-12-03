```python
from itertools import product, permutations, combinations
from collections import Counter
import base64, zlib
import networkx as nx
from pysat.solvers import Solver

# Lift the exhaustive two- and three-hole certificates. The other quotient
# vertices may now independently be bare or triangles. A successful lift
# also covers arbitrary pieces that can replace those bare/triangle templates
# in every exterior, by replacing them one at a time with the exterior fixed.
P = nx.petersen_graph()
N = [sorted(P[i]) for i in P]
autos = list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
R = (1,1,2,3)
trip = {
    (0,1,2):[9326,1324,6628,10115,10265,11184,10080,10092,7754,10299,2936,1620,10473,13866,10114,7402,7396,31498,9160,10111,1322,6661,6648,7430,31376,6823,11064,9126,10412,9201,14098,6722,6622,9161,9195,9323],
    (0,1,3):[2407,2462,3584,3251,2918,2370,2054,552,2891,2323,3279,9868,3201,2666,2470,2421,3306,2366],
    (0,2,6):[2,41,235,239,58,234,238,59,82,357,104,152,6,130,153,5,131,305],
    (0,2,8):[46,318,0,9,365,1624,410,1614,380,1750,87,487],
}
pair = {
    (0,1):("c-j+`l9dyZ6ylYX)zuZ$)s^Fw1d)=w03VhDp8",
           [0,1,2,4,5,6,9,13,14,70,71,72,75,76,81,82,85,93,107,154,648,654,718,723,756,797,812]),
    (0,2):("c-j->l@yfZ1tDHZUOph3k5`gUkWUf-6;uJW",[0,4])
}

def topology(S,T=()):
    expanded=set(S)|set(T)
    def end(x,y):return (x,N[x].index(y) if x in expanded else 0)
    g=nx.Graph()
    for x,y in P.edges:g.add_edge(end(x,y),end(y,x))
    for x in expanded:g.add_edges_from(combinations([(x,j) for j in range(3)],2))
    ports=[(x,j) for x in S for j in range(3)]
    ext=sorted(set(g)-set(ports))
    return ports,ext,dict(nx.all_pairs_shortest_path_length(g))

def rectangles(S):
    ports,ext,d=topology(S)
    links=[]
    for a,b in combinations(S,2):
        if b in N[a]:
            links.append((ports.index((a,N[a].index(b))),ports.index((b,N[b].index(a))),1))
        else:
            for x in (set(N[a])&set(N[b]))-set(S):
                links.append((ports.index((a,N[a].index(x))),ports.index((b,N[b].index(x))),2))
    reqs=set()
    for col in product(range(4),repeat=len(ext)):
        if any(col[i]==col[j] and d[x][y]<=R[col[i]]
               for i,x in enumerate(ext) for j,y in enumerate(ext[:i])):continue
        row=[]
        for p in ports:
            m,c,h=3,0,1
            for x,k in zip(ext,col):
                ell=d[x][p]
                if k<2 and ell==1:m&=~(1<<k)
                if k==2:c=max(c,3-ell)
                if k==3:h=max(h,4-ell)
            row.append(12*m+4*c+h)
        reqs.add(tuple(row))
    def meet(t,m,c,h):
        return 12*(t//12&m)+4*max(t//4%3,c)+max(t%4,h)
    for i,j,ell in links:
        new=set()
        splits=([(s,c,h,s^3,2-c,3-h) for s,c,h in product(range(4),range(3),(1,2))]
                if ell==1 else [(3,1,1,3,0,1),(3,0,1,3,1,1)])
        for r in reqs:
            for m,c,h,n,e,f in splits:
                a,b=meet(r[i],m,c,h),meet(r[j],n,e,f)
                if len(S)==3 and ((a//12==0 and a//4%3) or (b//12==0 and b//4%3)):continue
                q=list(r);q[i]=a;q[j]=b;new.add(tuple(q))
        reqs=new
    return sorted(reqs)

def action(S,h):
    ports=[(x,y) for x in S for y in N[x]]
    return tuple(ports.index((h[x],h[y])) for x,y in ports)

def covers(S):
    rr=rectangles(S)
    if S in pair:
        s,inds=pair[S]
        b=zlib.decompress(base64.b85decode(s.encode()))
        cover=set(tuple(b[i:i+6]) for i in range(0,len(b),6))|{rr[i] for i in inds}
    else:cover={rr[i] for i in trip[S]}
    assert cover<=set(rr)
    sym=[h for h in autos if set(map(h.get,S))==set(S)]
    out=set()
    for h in sym:
        p=action(S,h)
        for flip in range(2):
            def sign(t):
                if not flip:return t
                m=t//12
                return 12*((m&1)*2+(m>>1))+t%12
            out.add(tuple(sorted(tuple(sign(r[j]) for j in p) for r in cover)))
    return sorted(out),sym

def valid_covers(S,T,cc):
    ports,ext,d=topology(S,T)
    def lit(i,c):return 4*i+c+1
    f=[]
    for i,x in enumerate(ext):
        a=[lit(i,c) for c in range(4)]
        f.append(a);f.extend([-u,-v] for u,v in combinations(a,2))
        for j,y in enumerate(ext[:i]):
            f.extend([-lit(i,c),-lit(j,c)] for c,r in enumerate(R) if d[x][y]<=r)
    forb={}
    for j,p in enumerate(ports):
        for t in {r[j] for cover in cc for r in cover}:
            m,c,h=t//12,t//4%3,t%4
            forbid=[]
            for i,x in enumerate(ext):
                ell=d[p][x]
                if ell==1:forbid.extend(-lit(i,k) for k in (0,1) if m>>k&1)
                if ell+c<=2:forbid.append(-lit(i,2))
                if ell+h<=3:forbid.append(-lit(i,3))
            forb[j,t]=forbid
    # Use the graph with cliques at the holes as a LOWER distance bound.
    # No new path between different hole pieces can be shorter than in the
    # original certificate, since every added triangle replaces a bare site.
    with Solver(name="g4",bootstrap_with=f) as s:
        cache={}
        for cover in cc:
            for row in cover:
                if row not in cache:
                    assumptions=sorted({v for j,t in enumerate(row) for v in forb[j,t]})
                    cache[row]=s.solve(assumptions=assumptions)
                if not cache[row]:break
            else:return True
    return False

for S in [*pair,*trip]:
    cc,sym=covers(S)
    outside=sorted(set(P)-set(S))
    tested=set();yes=Counter();no=Counter();first=None
    for k in range(len(outside)+1):
        for T in combinations(outside,k):
            if T in tested:continue
            orb={tuple(sorted(h[x] for x in T)) for h in sym}
            tested.update(orb)
            ok=valid_covers(S,T,cc)
            (yes if ok else no)[k]+=len(orb)
            if not ok and first is None:first=T
    assert len(tested)==2**len(outside) and yes[0]==1
    print("holes",S,"alternative certified rectangle covers",len(cc),
          "lifted triangle masks",sum(yes.values()),"/",len(tested),
          "passed by triangle count",sorted(yes.items()),
          "not lifted",sorted(no.items()),"first unresolved",first,flush=True)
```
