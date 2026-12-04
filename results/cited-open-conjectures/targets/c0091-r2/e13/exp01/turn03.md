```python
from census26_burnside import conn
from functools import cache
from itertools import product
from math import comb
import networkx as nx

# Close a one-port shore after deleting its port w: join its two former
# neighbours to the terminals of K4-e. A diamond forces its terminal
# colours equal, so deleting it and restoring w preserves the colours
# seen by both former neighbours. Check the full relation, including
# external neighbours that are equal. Six colours suffice for all
# partitions of the four diamond vertices and two exterior positions.
words = ("0011","0012","0110","0112","0120","0122","0123")
def diamond_mask(k):
    mask = 0
    for bit,word in enumerate(words):
        p,q,x,y = map(int,word)
        for a,b in product(range(k),repeat=2):
            if (a != b and p not in (a,b,x) and q not in (a,b,y)
                and all(len(set(t))==2 for t in
                        ((p,q,b),(p,q,a),(a,b,x),(a,b,y)))):
                mask |= 1<<bit
                break
    return mask
print("diamond masks at four and unrestricted:",diamond_mask(4),diamond_mask(6))
assert diamond_mask(4)==diamond_mask(6)==3

F=nx.from_graph6_bytes(b"FFqbG")
D=nx.diamond_graph()
print("FFqbG internal bridges:",list(nx.bridges(F)),
      "contains diamond:",nx.algorithms.isomorphism.GraphMatcher(F,D).subgraph_is_monomorphic())
assert not list(nx.bridges(F))
assert not nx.algorithms.isomorphism.GraphMatcher(F,D).subgraph_is_monomorphic()

# For an FF-free order-26 graph cut at a bridge, the shore orders
# s are odd, 5..21. If s<=19, pad the shore to 24 with a bridgeless
# one-port cap of order 24-s not isomorphic to FFqbG. FFqbG cannot
# straddle the join, since it is internally bridgeless. If s=21,
# the diamond completion has order 24. It too is FF-free: all four
# diamond vertices belong to the same component after deleting bridges,
# while FFqbG contains no diamond. Any FF side disjoint from the
# diamond would also be an FF side before the replacement.
for t in range(5,20,2):
    B=(nx.complete_graph(4) if t==5 else nx.complete_bipartite_graph(3,3)
       if t==7 else nx.circular_ladder_graph((t-1)//2))
    u,v=next(iter(B.edges()))
    B.remove_edge(u,v)
    B.add_edges_from([(u,t-1),(v,t-1)])
    assert len(B)==t and sorted(dict(B.degree()).values())==[2]+[3]*(t-1)
    assert not list(nx.bridges(B)) and not nx.is_isomorphic(B,F)
print("checked padding cap orders:",list(range(5,20,2)))

# The supplied exact order-24 census now gives a four-colouring for
# each closure. On opening a shore, the one missing neighbour has two
# choices. Relabel each shore's chosen ordered pair (port,exterior)
# to (0,1) on one side and (1,0) on the other. Thus *every* FF-free
# bridged order-26 graph admits four, not just balanced bridge joins.

# Count the entire bridged shard, without double-counting graphs
# with several bridges or interchangeable terminal blocks.
@cache
def compositions(n):
    if not n: return ((),)
    return tuple((i,)+p for i in range(1,n+1) for p in compositions(n-i))

@cache
def residual(k,groups):
    # k indistinguishable cubic vertices; leaves coloured by group.
    return conn((k,)+groups) if k+sum(groups) else 0

def avoid(n,terminal_types,root=0):
    # Contract selected terminal blocks to leaves. If there are b
    # types of size s, evaluate the leaf-decoration polynomial at -b:
    # each permutation cycle of selected leaves contributes -b, NOT
    # (-b)^cycle_length. For each graph automorphism, summing over
    # invariant subsets then gives (1-1)^number_of_eligible_cycles.
    types=tuple(sorted(terminal_types.items()))
    @cache
    def rec(i,left,groups):
        if i==len(types):
            return residual(left,tuple(sorted(groups+((1,) if root else ()))))
        s,b=types[i]
        total=rec(i+1,left,groups)
        for m in range(1,left//s+1):
            # For h ordinary colours, first choose j distinct colours,
            # then prescribe their positive multiplicities in order.
            for p in compositions(m):
                j=len(p)
                negbin=(-1)**j*comb(b+j-1,j)
                total+=negbin*rec(i+1,left-s*m,tuple(sorted(groups+p)))
        return total
    return rec(0,n,())

# A bridgeless one-port shore of order s is counted by attaching a
# distinguished leaf and excluding proper terminal blocks away from
# that leaf. Every internal bridge has such a block on its far side.
B={}
for s in range(5,14,2):
    B[s]=avoid(s,B,root=1)
print("bridgeless one-port types:",B,flush=True)

# Every bridged cubic graph on n vertices has at least two terminal
# blocks. A smallest one has odd size <= n/2; it consists of one
# degree-two port and otherwise cubic vertices, with no internal bridge.
for n in range(8,27,2):
    total=residual(n,())
    bridgeless=avoid(n,{s:b for s,b in B.items() if 2*s<=n})
    ff=total-avoid(n,{7:1})
    other=total-bridgeless-ff
    assert min(bridgeless,other,ff)>=0
    print("order; FF (impossible), other bridged (four at 26), bridgeless, total:",
          n,ff,other,bridgeless,total,flush=True)
    if n==10: assert total-bridgeless==1
    if n==24: assert ff==83077
    if n==26: assert total==2094480864 and ff==1058582
```
