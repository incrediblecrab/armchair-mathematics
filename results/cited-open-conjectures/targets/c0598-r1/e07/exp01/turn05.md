```python
from itertools import combinations, combinations_with_replacement
from random import Random

# Two boundary layers. Within a label each layer is a circulant;
# across labels the same layer has matching edges. Cross-layer nonedges
# within a label are translates of an independent dominating set.
def bits(x):
    while x:
        t = x & -x
        yield t.bit_length()-1
        x ^= t

def circulant():
    rng = Random(271828)
    for n in range(19,54):
        full = (1<<n)-1
        def rot(x,h):
            return ((x<<h)|(x>>(n-h))) & full
        K = sum(1<<(j%n) for j in (0,-1,1,-7,7))
        closed = [rot(K,j) for j in range(n)]
        if any((K&~x).bit_count()<2 for x in closed[1:]): continue
        for trial in range(500):
            order = list(range(n))
            rng.shuffle(order)
            I = 0
            for j in order:
                if not I & closed[j]: I |= 1<<j
            # Every nonzero difference of translates has a member beyond
            # any one internal cop's reach. Reflection gives the dual check.
            if all(all((I & ~rot(I,h)) & ~x for x in closed) for h in range(1,n)):
                return n,tuple(bits(I))
    raise RuntimeError("no shift system selected")

def host(n,I,m=4):
    s,b,d=0,1,2
    B=[[3+i*n+t for t in range(n)] for i in range(m)]
    D=[[3+(m+i)*n+t for t in range(n)] for i in range(m)]
    Z={A:3+2*m*n+k for k,A in enumerate(combinations(range(m),2))}
    E=[0]*(3+2*m*n+len(Z))
    def edge(v,w):
        assert v!=w
        E[v] |= 1<<w
        E[w] |= 1<<v
    edge(s,b); edge(s,d)
    for i in range(m):
        for t in range(n):
            edge(b,B[i][t]); edge(d,D[i][t])
            for L in (B,D):
                for h in (1,7): edge(L[i][t],L[i][(t+h)%n])
                for j in range(i): edge(L[i][t],L[j][t])
                for A,z in Z.items():
                    if i in A: edge(L[i][t],z)
            for j in range(m):
                for w in range(n):
                    if i!=j or (w-t)%n not in I: edge(B[i][t],D[j][w])
    return E,B,D,Z

def marked_counts(E):
    Q=((1<<len(E))-1)&~7
    end,short,long=0,0,0
    for x,y in [(1,2),(2,1)]:
        neutral=Q&~(E[x]|E[y])
        for i in bits(Q&E[x]):
            U=Q&~(E[x]|E[i]|1<<i)
            # s-x-i-j-k-l: k,l must form an edge in U.
            if any(E[k]&U for k in bits(U)):
                for j in bits(E[i]&Q&~E[x]):
                    for k in bits(E[j]&U):
                        end+=(E[k]&U&~(E[j]|1<<j)).bit_count()
            if E[y]>>i&1: continue
            for j in bits(neutral&E[i]):
                # y-s-x-i-j-k
                long+=(E[j]&neutral&~E[i]).bit_count()
                # k-y-s-x-i-j
                short+=(E[y]&Q&~(E[x]|E[i]|E[j])).bit_count()
    return end,long,short

n,I=circulant()
E,B,D,Z=host(n,I)
N=len(E); full=(1<<N)-1; Q=full&~7
cl=[e|1<<j for j,e in enumerate(E)]
reachable=1
while True:
    new=reachable
    for j in bits(reachable): new |= E[j]
    if new==reachable: break
    reachable=new
assert reachable==full
print("cycle order",n,"I",I,"host order",N,"edges",sum(e.bit_count() for e in E)//2,flush=True)
paths=marked_counts(E)
print("marked induced P6 counts (endpoint s, tails 0+3, tails 1+2)",paths,flush=True)
assert paths==(0,0,0)

# Check the stronger invariant: for EVERY final cop pair D and every
# r in Q not occupied by D, some Q-reply avoids the closed neighborhoods.
# From a safe start no legal cop move can land on r. Thus this condition,
# if true, certifies the entire safe set is already a fixed point.
minimum=N; failed=0; first=None; states=0; restricted_states=0; checked=0
for a,b in combinations_with_replacement(range(N),2):
    safe=Q&~(cl[a]|cl[b])
    states+=safe.bit_count()
    if a!=0: restricted_states+=safe.bit_count()
    for r in bits(Q&~((1<<a)|(1<<b))):
        nr=(cl[r]&safe).bit_count()
        checked+=1
        minimum=min(minimum,nr)
        if not nr:
            failed+=1
            if first is None: first=(a,b,r)
print("postmove triples",checked,"min replies",minimum,"failed",failed,"first",first,
      "safe states incl marker cop",states,"without marker cop",restricted_states,flush=True)

# A seed with du=dv=uv=0 and another with just uv=1.
for v in [Z[0,2],Z[0,3]]:
    c=B[0][0]; r=D[0][I[0]]; z=Z[0,1]; u=B[2][1]
    vs=(0,1,c,z,r,2,u,v)
    expected={(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(1,6),(4,6),(2,7),(4,7)}
    opt=bool(E[u]>>v&1)
    if opt: expected.add((6,7))
    assert {ij for ij in combinations(range(8),2) if E[vs[ij[0]]]>>vs[ij[1]]&1}==expected
    req=[(1,c,r),(c,z,u),(1,z,v)]
    print("seed",4*int(opt),vs,"requirements",req,"safe",
          [not ((cl[a]|cl[b])>>w&1) for a,b,w in req],flush=True)

P=B[0][:7]
assert all(bool(E[v]>>w&1)==(j==i+1) for i,v in enumerate(P) for j,w in enumerate(P) if i<j)
dom=(1,2,B[0][0],B[1][0],B[2][0])
U=0
for v in dom: U |= cl[v]
assert U==full
print("global induced P7",P,"global dominating 5-set",dom,flush=True)
```
