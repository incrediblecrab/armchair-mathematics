```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import factorial
import networkx as nx

# Count labelled H, not just forest isomorphism types, at the intermediate
# screens. A surviving H has a unique completion at z from its deficits.
# Work with variable matching endpoints and divide by their orbit at the end.
def treecode(g, centers, colors):
    def go(x,p):
        return colors[x], tuple(sorted(go(y,x) for y in g[x] if y!=p))
    return min(go(x,-1) for x in centers)

lib = defaultdict(set)
for j in range(5,11):
    for g in nx.nonisomorphic_trees(j):
        centers = nx.center(g)
        color = nx.bipartite.color(g)
        leaves = {i for i in g if len(g[i])==1}
        for flip in (0,1):
            R = {i for i in g if color[i]==flip}
            C = set(g)-R
            if len(R)>8 or len(C)>7: continue
            for ex in [-1]+sorted(C):
                if j+(ex>=0)+len(leaves-{ex})>10: continue
                if any(len(g[i])>4+(i==ex) for i in g): continue
                for zr,zc in product([-1]+sorted(R),[-1]+sorted(C)):
                    if zr>=0 and zc in g[zr]: continue
                    labs = {i:(int(i in C),int(i in (zr,zc)),int(i==ex)) for i in g}
                    sig = (len(R),len(C),int(zr>=0),int(zc>=0),int(ex>=0))
                    lib[sig].add(treecode(g,centers,labs))

def pairs():
    want = (8,7,1,1,1)
    for s,trees in lib.items():
        r = tuple(a-b for a,b in zip(want,s))
        if r not in lib or r<s: continue
        for g,h in product(trees,lib[r]):
            if s!=r or g<=h: yield g,h

@cache
def aut(tree):
    lab,kids=tree
    a=1
    for kid in kids: a*=aut(kid)
    for m in Counter(kids).values(): a*=factorial(m)
    # The two centers, when present, have opposite colors, so neither
    # a color-preserving automorphism nor its inverse can exchange them.
    return a

def decode(f):
    off=[6,0]
    groups=[]
    N=[[0]*14 for _ in range(2)]
    D=[[3]*14 for _ in range(2)]
    for tree in f:
        group=[]
        def rec(t,p):
            (s,z,e),kids=t
            i=13 if z else off[s]
            off[s]+=not z
            D[s][i]=4+e
            if p is not None:
                N[s][i]|=1<<p
                N[1-s][p]|=1<<i
            group.append((s,i))
            for child in kids: rec(child,i)
        rec(tree,None)
        groups.append(group)
    assert off==[13,6]
    return groups,N,D

@cache
def matrices(pending,free):
    # Loopless light block. A pending row has its own forbidden diagonal
    # column. Processed diagonal columns and the z column are unrestricted.
    # Sorting quotients only the subproblem; multiplicities of choices remain.
    if not pending: return int(not any(free))
    n=len(pending)
    if any(c>=n for _,c in pending) or any(c>n for c in free): return 0
    (d,own),*rest=pending
    cols=[c for _,c in rest]+list(free)
    ways=Counter()
    for js in combinations([j for j,c in enumerate(cols) if c],d):
        v=cols.copy()
        for j in js: v[j]-=1
        rem=tuple(sorted((r,v[j]) for j,(r,c) in enumerate(rest)))
        loose=tuple(sorted(c for c in [own]+v[len(rest):] if c))
        ways[rem,loose]+=1
    return sum(m*matrices(*k) for k,m in ways.items())

def block(vertices,side,N,D):
    ans=Counter()
    cap=[D[side][i]-N[side][i].bit_count() for i in vertices]
    cz=D[side][13]-N[side][13].bit_count()
    for matched in combinations(range(len(vertices)),2):
        pending=tuple(sorted((3-(j in matched),c) for j,c in enumerate(cap)))
        tag=('z' if D[1][13]==5 else
             'matched A' if side==1 and any(D[1][vertices[j]]==5 for j in matched)
             else 'unmatched A')
        ans[tag]+=matrices(pending,(cz,) if cz else ())
    return ans

@cache
def containers(x,y,u):
    others=[i for i in range(14) if i not in (x,y)]
    return tuple((1<<x)+sum(1<<j for j in js) for js in combinations(others,u+1))

def screen(groups,N,D):
    strongest=2
    for group in groups:
        L=[(s,x) for s,x in group if N[s][x].bit_count()==1]
        slack=10-sum(D[s][i]-3 for s,i in group)-sum(D[s][i]==4 for s,i in L)
        for s,x in L:
            low,light=((63,8128),(8128,63))[s]
            y=N[s][x].bit_length()-1
            stage=0
            for u in range(3,4+slack):
                for K in containers(x,y,u):
                    avail=K^(1<<x)
                    if (avail&light).bit_count()<D[s][x]-1: continue
                    fixed=full=0
                    while avail:
                        bit=avail&-avail
                        avail^=bit
                        i=bit.bit_length()-1
                        if N[s][i]&~K: continue
                        fixed+=1
                        v=K^bit
                        if bit&low:
                            capacity=(v&~light).bit_count()+min(1,(v&light).bit_count())
                        else:
                            capacity=N[s][i].bit_count()+(v&light).bit_count()
                        full+=capacity>=D[s][i]
                    if fixed>=u-1: stage=max(stage,1)
                    if full>=u-1:
                        stage=2
                        break
                if stage==2: break
            strongest=min(strongest,stage)
            if not strongest: return 0
    return strongest

counts=[Counter() for _ in range(3)]
types=Counter()
for f in pairs():
    groups,N,D=decode(f)
    k=screen(groups,N,D)
    types[k,D[1][13]==5]+=1
    assert f[0]!=f[1]
    denom=aut(f[0])*aut(f[1])
    lab,rem=divmod(factorial(6)*factorial(7),denom)
    assert rem==0
    aa=block(list(range(6)),1,N,D)
    bb=sum(block(list(range(6,13)),0,N,D).values())
    for name,m in aa.items():
        for j in range(k+1):
            counts[j][name]+=2*lab*m*bb

print("forest types by strongest passed stage and exception-at-z:",sorted(types.items()))
raw={"matched A":35087372942430265631359,"unmatched A":33369173808166777634080,
     "z":36290380526480113151184}
for name,orbit in [('matched A',2),('unmatched A',4),('z',1)]:
    result=[raw[name]]
    for hist in counts:
        # 630 two-edge matchings, then orbit size for the exceptional label.
        num,rem=divmod(hist[name],630*orbit)
        assert not rem
        result.append(num)
    assert all(x>=y for x,y in zip(result,result[1:]))
    print(name,"anchored matching and fixed exceptional label:",
          "raw / leaf-budget / root+fixed-neighbor / all-local-degree",result,flush=True)
```
