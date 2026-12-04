```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

# Two tests with negative generator trace. Independent join grades throughout.
# Degree 3: (radius-2 hexagon) * [0,6] * Delta_3, tetrahedron vertices cycled.
# Degree 4: (radius-2 hexagon) * (radius-2 diamond), both rims rotated one step.
# Each polygon has three triangulations: coarse spokes, midpoint refinement,
# and the simultaneous diagonal flip around the central vertex.
def polygon(q, mode, off):
    rim = ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)) if q==6 else (
        (1,0),(0,1),(-1,0),(0,-1))
    add=lambda p,r:tuple(x+y for x,y in zip(p,r))
    pts=[(0,0)]+[add(v,v) for v in rim]+[add(rim[i],rim[(i+1)%q]) for i in range(q)]+list(rim)
    O=off
    C=lambda i:off+1+i%q
    E=lambda i:C(i)+q
    M=lambda i:E(i)+q
    fs=[]
    for i in range(q):
        if mode==0:
            fs.extend([(O,C(i),E(i)),(O,E(i),C(i+1))])
        else:
            fs.extend([(M(i),C(i),E(i)),(M(i+1),E(i),C(i+1))])
            if mode==1:
                fs.extend([(O,M(i),E(i)),(O,E(i),M(i+1))])
            else:
                fs.extend([(O,M(i),M(i+1)),(M(i),E(i),M(i+1))])
    edges=Counter(tuple(sorted(x)) for f in fs for x in combinations(f,2))
    boundary={v for edge,n in edges.items() if n==1 for v in edge}
    vols=[]
    for f in fs:
        (x,y),(a,b),(c,d)=(pts[v-off] for v in f)
        vols.append(abs((a-x)*(d-y)-(b-y)*(c-x)))
    assert sum(vols)==4*q and set(vols)==({2} if mode==0 else {1})
    S={():({(v,) for f in fs for v in f if v not in boundary},
           {x for x,n in edges.items() if n==2})}
    if mode==0:
        for i in range(q):
            # The only nonzero residue in either adjacent triangle is the
            # midpoint of the internal long spoke, not an open-triangle box.
            x=(O,C(i))
            S[x]=({x},{tuple(sorted(f)) for f in fs if set(x)<=set(f)})
    perm={O:O}
    for V in (C,E,M):
        perm.update({V(i):V(i+1) for i in range(q)})
    tr=lambda e:1+((2,1,-1,-2,-1,1) if q==6 else (2,0,-2,0))[e%q]
    interior=lambda n,e:1+int(e%q==0)*q*(2*n-1)*(2*n)//2
    return S,perm,tr,interior,3,1

def segment(off):
    v=[off+i for i in range(4)]  # coordinates 0,2,4,6
    edges=set(zip(v,v[1:]))
    S={():({(x,) for x in v[1:-1]},edges)}
    S.update({x:({x},set()) for x in edges})  # one height-one box per interval
    return S,{x:x for x in v},lambda e:2,lambda n,e:6*n-1,2,1

def tetra(off):
    x=tuple(range(off,off+4))
    return {():({x},set())},{v:off+(v-off+1)%4 for v in x},lambda e:4*int(e%4==0),(
        lambda n,e:1 if n==4 else 4*int(e%4==0)),4,4  # only n=4,5 needed

def test(factors):
    N=sum(f[4] for f in factors); r=sum(f[5] for f in factors); s=N-r
    perm={v:w for f in factors for v,w in f[1].items()}
    power=[{v:v for v in perm}]
    for _ in range(12): power.append({v:perm[w] for v,w in power[-1].items()})
    assert power[12]==power[0] and all(power[i]!=power[0] for i in range(1,12))
    def mv(x,e): return tuple(sorted(power[e][v] for v in x))
    def trV(e): return sum(f[2](e) for f in factors)
    def I(extra,e):
        return sum(prod(f[3](f[5]+int(j==i),e) for j,f in enumerate(factors))
                   for i in (range(len(factors)) if extra else [-1]))
    from math import prod
    h=[I(1,e)-trV(e)*I(0,e) for e in range(12)]
    keys=set(product(*(f[0] for f in factors)))
    compstats=Counter(); negative=[]; heights=Counter(); total=[0]*12
    while keys:
        b=min(keys)
        moves=[tuple(mv(z,e) for z in b) for e in range(12)]
        B=[e for e in range(12) if moves[e]==b]
        orb=len(set(moves)); keys-=set(moves)
        hbox=sum(bool(z) for z in b)
        data=[f[0][z] for f,z in zip(factors,b)]
        def faces(inc):
            return {sum(t,()) for i in (range(len(data)) if inc else [-1])
                    for t in product(*(a[int(j==i)] for j,a in enumerate(data)))}
        L,R=faces(False),faces(True)
        a=len(next(iter(L))); e_star=N-a
        assert hbox+e_star==s  # in particular NO box ends at s-1
        heights[hbox]+=1
        def rep(x): return min(mv(x,e) for e in B)
        def stab(x): return [e for e in B if mv(x,e)==x]
        left,right={rep(x) for x in L},{rep(x) for x in R}
        G=nx.MultiGraph(); G.add_nodes_from(left|right)
        for y in right:
            flags={min(mv(x,e) for e in stab(y)) for x in combinations(y,a) if x in L}
            for x in flags: G.add_edge(rep(x),y)
        def tq(x,e): return trV(e)-sum(power[e][v]==v for v in x)
        cost={}
        for x in left:
            st=stab(x); k=sum(tq(x,e) for e in st)
            assert k%len(st)==0
            cost[x]=k//len(st)
            assert 0<=cost[x]<G.degree(x)
        chi={e:sum(mv(y,e)==y for y in R)-sum(tq(x,e) for x in L if mv(x,e)==x)
             for e in B}
        for e,c in chi.items(): total[e]+=orb*c
        cnt=0
        for nodes in nx.connected_components(G):
            lft=nodes&left; rt=nodes&right
            beta=G.subgraph(nodes).number_of_edges()-len(nodes)+1
            inv=len(rt)-sum(cost[x] for x in lft)
            dim=sum(len(B)//len(stab(y)) for y in rt)-e_star*sum(
                len(B)//len(stab(x)) for x in lft)
            compstats[beta,dim,inv]+=1; cnt+=inv
        assert cnt*len(B)==sum(chi.values())
        if chi.get(1,0)<0:
            # At a fixed minimum face tau, restriction to its closed star
            # is equivariant. Its complete link supplies a separate invariant
            # certificate: ray orbits minus fixed dimension of the quotient.
            bounds=[]
            for x in left:
                if mv(x,1)!=x: continue
                rays={next(iter(set(y)-set(x))) for y in R if set(x)<set(y)}
                rayorbits=len({min(power[e][v] for e in B) for v in rays})
                bound=rayorbits-cost[x]
                assert bound>=1
                bounds.append(bound)
            assert bounds and max(bounds)<=cnt
            negative.append((hbox,chi[1],cnt,tuple(sorted(bounds))))
    assert total==h and sum(h)%12==0
    return (I(0,0),I(1,0)),tuple(h[e] for e in (0,6,4,3,2,1)),sum(h)//12,(
        sorted(heights.items()),sorted(negative),sorted(compstats.items()))

for family in (3,4):
    for i,j in product(range(3),range(1 if family==3 else 3)):
        factors=[polygon(6,i,0)]+([segment(30),tetra(40)] if family==3 else [polygon(4,j,30)])
        interior,traces,mult,(boxes,neg,cc)=test(factors)
        print("degree/modes",family,(i,j),"I_r,I_r+1",interior,"order traces",traces,"trivial",mult)
        print(" box orbits by height",boxes,"negative full-stabilizer stars (height,trace,trivial,local bounds)",neg)
        print(" components ((cycle rank,dim,trivial),count)",cc)
```
