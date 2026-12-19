```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb

# Independent coefficient check using only decagon Ptolemy relations.
T = [(1,9),(1,8),(2,8),(2,7),(3,7),(3,6),(4,6)]
zero = (0,)*7
one = Counter({zero:1})
def mul(P,Q):
    out = Counter()
    for u,c in P.items():
        for v,d in Q.items():
            out[tuple(x+y for x,y in zip(u,v))] += c*d
    return out

def cross(a,b,i,j):
    return a<i<b<j or i<a<j<b

@lru_cache(None)
def P(a,b):
    if a>b: return P(b,a)
    if b-a in (1,9): return one
    if (a,b) in T:
        i = T.index((a,b))
        return Counter({tuple(int(i==j) for j in range(7)):1})
    k = next(k for k,(i,j) in enumerate(T) if cross(a,b,i,j))
    i,j = T[k]
    numerator = mul(P(a,i),P(b,j)) + mul(P(a,j),P(b,i))
    return Counter({u[:k]+(u[k]-1,)+u[k+1:]:v for u,v in numerator.items()})

arcs = [(0,5),(6,9),(1,3)]
assert all(not cross(*A,*B) for A,B in combinations(arcs,2))
print("diagonals and crossed seed indices:",
      [(A,[k+1 for k,B in enumerate(T) if cross(*A,*B)]) for A in arcs])
print("P13:",sorted(P(1,3).items()))
assert P(1,3)==Counter({(0,0,0,-1,1,0,0):1,
                        (0,0,-1,-1,0,0,0):1,
                        (0,1,-1,0,0,0,0):1})
base = mul(mul(P(0,5),P(0,5)),P(6,9))
assert sum(base.values())==34**2*8

# In a direction-2 slice, beta from the base must have this invariant key:
# (alpha1,alpha6,alpha7,alpha5-alpha3-b).
groups = defaultdict(list)
for u,v in base.items():
    groups[u[0],u[5],u[6],u[4]-u[2]].append((u[1],u[2],u[3],v))
key = (-1,0,-1,0)
G = sorted(groups[key])
def exact(b,H,T0,key=key):
    out = Counter()
    for s,i,j,c in groups[key]:
        h,t = H+i,T0-j
        if 0<=t<=h<=b:
            out[s+t] += c*comb(b,h)*comb(h,t)
    return dict(sorted(out.items()))

assert list(exact(96,54,53).items()) == list(zip(range(51,55),[
    465478956833445419375158129440,537586856727584813799881274240,
    85902454656496495966844094240,13794554762357101542120949440]))
print("Ptolemy verified the b=96 row")

lo3 = min(i for s,i,j,c in G)
lo4 = min(j for s,i,j,c in G)
mx34 = max(i+j for s,i,j,c in G)
K = mx34-lo3-lo4
loq = min(s-j for s,i,j,c in G)
hiq = max(s-j for s,i,j,c in G)
terms = [(s-j-loq,j-lo4,mx34-i-j,i-lo3,c) for s,i,j,c in G]

@lru_cache(None)
def falls(n):
    w = [1]
    for k in range(K):
        w.append(w[-1]*(n-k))
    return w

def scaled(n1,n2,n3):
    A,B,C = falls(n1),falls(n2),falls(n3)
    v = [0]*(hiq-loq+1)
    for k,i,j,l,c in terms:
        v[k] += c*A[i]*B[j]*C[l]
    return v

def defects(v):
    lc = next((i for i in range(1,len(v)-1) if v[i]**2<v[i-1]*v[i+1]),None)
    down = False
    for i in range(1,len(v)):
        if v[i]<v[i-1]: down=True
        if down and v[i]>v[i-1]: return lc,True
    return lc,False

def record(n1,n2,n3):
    b = n1+n2+n3-K
    T0,H = n1+lo4,b-n3-lo3
    r = exact(b,H,T0)
    print("b",b,"alpha", (key[0],"q",-H,T0-b,b-H+key[3],key[1],key[2]),
          "row",r)
    print("base contributions: (beta2,beta3,beta4,base coefficient,h,t,output q)")
    print([(s,i,j,c,H+i,T0-j,s+T0-j) for s,i,j,c in G
           if 0<=T0-j<=H+i<=b])
    sc = scaled(n1,n2,n3)
    for i,x in enumerate(sc):
        for j,y in enumerate(sc):
            assert x*r.get(T0+loq+j,0)==y*r.get(T0+loq+i,0)
    return b

def minimize():
    for b in range(1,97):
        total = b+K
        for n2 in range(total+1):
            for n1 in range(total-n2+1):
                n3 = total-n2-n1
                lc,valley = defects(scaled(n1,n2,n3))
                if lc is not None or valley:
                    print("least failing b in this invariant group; valley?",valley)
                    record(n1,n2,n3)
                    return
minimize()

def seek_valley():
    grid = list(range(13))+[16,24,32,48,64,96,128,256,512,1024,4096,10**6]
    tested = 0
    for ns in product(grid,repeat=3):
        if sum(ns)<=K: continue
        tested += 1
        if defects(scaled(*ns))[1]:
            print("UNIMODALITY FAILURE")
            if sum(ns)-K<=10000: record(*ns)
            else: print("normalized counts",ns,"scaled row",scaled(*ns))
            return
    print("no valley in",tested,"normalized count triples in the same group")
seek_valley()
```
