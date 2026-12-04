```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx

# For any nonperiod a, h(x)=g(x)-g(x+a) satisfies
# <h,Lh> = 2<h,Lg> <= (u0+u1)||h||^2:
# on each differing pair the two endpoint loads sum to at most u0+u1.
# Hence some Walsh character b with b.a=1 has column cut <= (u0+u1)/2.
# After quotienting periods, these cheap characters span the entire dual.
# Take a basis of them: the column matrix has at most k ones per row.
#
# Generate the actual column profiles for the two outstanding small boxes
# at rank 7. Both have k=3 and multiplicity <=2 (for caps (3,3), a
# tripled sensitive direction propagates across all other directions,
# forcing rank one). In either box, the doubled types on any one coset of
# their span yield at most 2 units of packing: restrict to one copy each.
# The resulting table has false sensitivity <=1 and true sensitivity <=2.
# Its true components are subcubes distance >=3 apart, of codim <=2, so
# there is at most one. A false base then has a one-coordinate certificate
# unless the slice is constant. Every active doubled type is fixed in some
# such cube, so all doubled types are independent (lift to the type cube;
# a period cannot change a fixed coordinate of a nonempty single subcube).

def rank(xs):
    piv = {}
    for a in xs:
        while a:
            j = a.bit_length()
            if j not in piv:
                piv[j] = a
                break
            a ^= piv[j]
    return len(piv)

def profiles(r, u0, Q):
    k = 3
    units = [1<<i for i in range(r)]
    choices = sorted((i for i in range(1,1<<r) if i.bit_count()>1),
                     key=lambda a: (a.bit_count(),a))
    coords = {a:tuple(i for i in range(r) if a>>i&1) for a in choices}
    for W in range(2*Q-u0+1, k*r+1):
        for H in range(max(0,2*W-r*(k+1)), min(r,W//2)+1):
            if W-2*H+2<=Q: continue
            for du in range(H+1):
                for su in range(r-du+1):
                    U = [2]*du+[1]*su+[0]*(r-du-su)
                    left = W-sum(U)
                    if left<2*(H-du) or 2*left>k*r-sum(U): continue
                    cols = [(a,m) for a,m in zip(units,U) if m]
                    deg = U.copy()
                    def extend(start, left, doubles):
                        if left==0:
                            if doubles==0 and rank(a for a,m in cols)==r and \
                               rank(a for a,m in cols if m==2)==H:
                                yield W,H,tuple(cols)
                            return
                        slack=k*r-sum(deg)-2*left
                        for z in range(start,len(choices)):
                            a=choices[z]; J=coords[a]
                            if len(J)-2>slack: break
                            for m in (1,2):
                                if m>left or doubles<(m==2) or left-m<2*(doubles-(m==2)):
                                    continue
                                if m*(len(J)-2)>slack or any(deg[j]+m>k for j in J):
                                    continue
                                for j in J: deg[j]+=m
                                cols.append((a,m))
                                yield from extend(z+1,left-m,doubles-(m==2))
                                cols.pop()
                                for j in J: deg[j]-=m
                    yield from extend(0,left,H-du)

def graph(cols,r):
    G=nx.Graph()
    G.add_nodes_from((j,{"c":"r"}) for j in range(r))
    for z,(a,m) in enumerate(cols,r):
        G.add_node(z,c=str(m))
        G.add_edges_from((z,i) for i in range(r) if a>>i&1)
    return G

def quotient(cols,r):
    heavy=[a for a,m in cols if m==2]
    basis=heavy.copy()
    for i in range(r):
        if rank(basis+[1<<i])>len(basis): basis.append(1<<i)
    H=len(heavy)
    X=[0]
    for b in basis: X += [a^b for a in X]
    return Counter({j:sum(m for a,m in cols if X.index(a)>>H==j)
                    for j in range(1,1<<(r-H))})

for u0,u1,Q in [(3,3,9),(2,4,8)]:
    seen={}
    raw=Counter()
    unique=Counter()
    remain=[]
    for W,H,cols in profiles(7,u0,Q):
        raw[W,H]+=1
        G=graph(cols,7)
        key=(W,H,nx.weisfeiler_lehman_graph_hash(G,node_attr="c"))
        group=seen.setdefault(key,[])
        if any(nx.is_isomorphic(G,F,node_match=lambda a,b:a["c"]==b["c"]) for F in group):
            continue
        group.append(G); unique[W,H]+=1
        d=quotient(cols,7)
        if u1==3 and H:
            # At every coset selecting heavy type i the function is a
            # literal. A light direction to a different selector (or to a
            # constant) disagrees at half the vertices. The residual load
            # is <=1. Thus each selector region has outer degree <=2.
            # One of the H distinct regions has size <=floor(2^(r-H)/H);
            # at most size-1 nonzero quotient directions can stay inside.
            size=(1<<(7-H))//H
            if size==0 or sum(d.values())-sum(sorted(d.values(),reverse=True)[:size-1])>2:
                continue
        remain.append((W,H,cols))
    print("caps",(u0,u1),"threshold",Q,"labelled",sorted(raw.items()),
          "row-permutation classes",sorted(unique.items()),
          "remaining",sorted(Counter((w,h) for w,h,_ in remain).items()),flush=True)
    if 0<len(remain)<=3: print(remain)
```
