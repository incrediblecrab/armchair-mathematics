```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
import random

# Finish the HS sieve for the order-7920 and order-40320 stabilizer types.
hs = {1:[1],2:[5775,15400],3:[123200],4:[11550,173250,693000],
      5:[88704,147840,1774080],6:[1232000,1848000],7:[6336000],
      8:[2772000]*3,10:[2217600]*2,11:[4032000]*2,12:[3696000],
      15:[2956800],20:[2217600]*2}
def sieve(ambient, counts):
    return sum(sum(sorted(v)[:max(0,len(v)-counts[d])]) for d,v in ambient.items())
def parts(n,k=1):
    if n==0:
        yield ()
    for i in range(k,n+1):
        for t in parts(n-i,i):
            yield (i,)+t
for name,ct in [("M11",Counter({1:1,2:1,3:1,4:1,5:1,6:1,8:2,11:2})),
                ("S8",Counter(lcm(*t) for t in parts(8)))]:
    L=sieve(hs,ct)
    print("HS /",name,"ordinary-class sieve",L,Fraction(L,44352000),
          "325L-89|HS|",325*L-89*44352000,flush=True)

# Construct J2 from its rank-three graph. Construct the point stabilizer
# PSU3(3) first, acting on its 63 nonsingular projective points and the
# 36 cosets of a subgroup of order 168.
from sympy.combinatorics import Permutation, PermutationGroup
rng=random.Random(236325)
def pg(gs):
    return PermutationGroup([Permutation(list(a)) for a in gs])
def mul(p,q):
    return q.translate(p+bytes(256-len(p)))
def inv(p):
    q=bytearray(len(p))
    for i,j in enumerate(p):
        q[j]=i
    return bytes(q)
def order(p):
    seen=bytearray(len(p))
    d=1
    for i in range(len(p)):
        if not seen[i]:
            j,k=i,0
            while not seen[j]:
                seen[j]=1
                j=p[j]
                k+=1
            d=lcm(d,k)
    return d
def closure(gs,limit):
    e=bytes(range(len(gs[0])))
    Q,seen=[e],{e}
    for x in Q:
        for s in gs:
            y=mul(s,x)
            if y not in seen:
                seen.add(y)
                if len(seen)>limit:
                    return None
                Q.append(y)
    return seen

add=[[((a%3+b%3)%3)+3*((a//3+b//3)%3) for b in range(9)] for a in range(9)]
times=[[((a%3*(b%3)-a//3*(b//3))%3)+3*((a%3*(b//3)+a//3*(b%3))%3)
        for b in range(9)] for a in range(9)]
conj=[a%3+3*((-a//3 if a%3==0 else -(a//3))%3) for a in range(9)]
assert all(conj[a]==times[a][times[a][a]] for a in range(9))
recip=[0]+[times[a].index(1) for a in range(1,9)]
def dot(x,y):
    a,b,c=(times[u][conj[v]] for u,v in zip(x,y))
    return add[a][add[b][c]]
def norm(x):
    k=recip[next(a for a in x if a)]
    return tuple(times[k][a] for a in x)
P=sorted({norm(x) for x in product(range(9),repeat=3) if dot(x,x)})
pi={v:i for i,v in enumerate(P)}
assert len(P)==63
refs=[]
for v in P:
    h=recip[dot(v,v)]
    perm=[]
    for x in P:
        k=times[h][dot(x,v)]  # -2 = 1 in F3
        perm.append(pi[norm(tuple(add[a][times[k][b]] for a,b in zip(x,v)))])
    refs.append(bytes(perm))
Kgens=[]
H={bytes(range(63))}
for s in refs:
    if s not in H:
        Kgens.append(s)
        H=closure(Kgens,6048)
        assert H is not None
        if len(H)==6048:
            break
assert len(H)==6048
a=refs[0]
U=None
for b in sorted(H):
    if order(b)==3 and order(mul(a,b))==7:
        U=closure([a,b],168)
        if U is not None and len(U)==168:
            break
assert U is not None and len(U)==168
cosets,ci=[],{}
for h in sorted(H):
    if h not in ci:
        i=len(cosets)
        cosets.append(h)
        for u in U:
            ci[mul(h,u)]=i
assert len(cosets)==36 and len(ci)==6048
hgens=[bytes([0]+[1+ci[mul(s,h)] for h in cosets]+[37+s[i] for i in range(63)])
       for s in Kgens]

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def mask(it):
    return sum(1<<i for i in it)
def mv(s,x):
    return mask(s[i] for i in bits(x))
def pairorbit(seed):
    q,seen=[seed],{seed}
    for i,j in q:
        for s in hgens:
            t=tuple(sorted((s[i],s[j])))
            if t not in seen:
                seen.add(t)
                q.append(t)
    return seen
def edge_options(domain,vertex,degree):
    left=set(domain)
    obs=[]
    while left:
        o=pairorbit(min(left))
        assert o<=left
        left-=o
        obs.append((o,sum(vertex in p for p in o)))
    return [set().union(*(o for o in c)) for k in range(len(obs)+1)
            for oc in combinations(obs,k) if sum(d for _,d in oc)==degree
            for c in [[o for o,_ in oc]]]
A,B=range(1,37),range(37,100)
opt=[edge_options(combinations(A,2),1,14),
     edge_options(product(A,B),1,21),
     edge_options(combinations(B,2),37,24)]
graphs=[]
for X,Y,Z in product(*opt):
    adj=[0]*100
    for i,j in X|Y|Z|{(0,a) for a in A}:
        adj[i]|=1<<j
        adj[j]|=1<<i
    if all(x.bit_count()==36 for x in adj) and all(
       (adj[i]&adj[j]).bit_count()==(14 if (adj[i]>>j)&1 else 12)
       for i,j in combinations(range(100),2)):
        graphs.append(adj)
print("J2 graph orbital choices",list(map(len,opt)),"SRG completions",len(graphs),flush=True)
assert graphs
ALL=(1<<100)-1
I=bytes(range(100))
def automorphism(adj,target):
    def search(A,B):
        while True:
            changed=False
            for u,v in zip(A,B):
                aa,bb=[],[]
                for a,b in zip(A,B):
                    if a.bit_count()==1:
                        aa.append(a)
                        bb.append(b)
                        continue
                    da,db=defaultdict(int),defaultdict(int)
                    for i in bits(a):
                        da[(adj[i]&u).bit_count()]|=1<<i
                    for i in bits(b):
                        db[(adj[i]&v).bit_count()]|=1<<i
                    if da.keys()!=db.keys() or any(da[k].bit_count()!=db[k].bit_count()
                                                   for k in da):
                        return None
                    for k in sorted(da):
                        aa.append(da[k])
                        bb.append(db[k])
                if len(aa)>len(A):
                    A,B,changed=aa,bb,True
                    break
            if not changed:
                break
        if len(A)==100:
            p=bytearray(100)
            for a,b in zip(A,B):
                p[a.bit_length()-1]=b.bit_length()-1
            p=bytes(p)
            return p if all(mv(p,x)==adj[p[i]] for i,x in enumerate(adj)) else None
        j=min((i for i,a in enumerate(A) if a.bit_count()>1),key=lambda i:A[i].bit_count())
        a=A[j]&-A[j]
        candidates=list(bits(B[j]))
        rng.shuffle(candidates)
        for k in candidates:
            b=1<<k
            p=search(A[:j]+[a,A[j]^a]+A[j+1:],B[:j]+[b,B[j]^b]+B[j+1:])
            if p is not None:
                return p
        return None
    t=1<<target
    return search([1,ALL^1],[t,ALL^t])
N=604800
gg=None
for adj in graphs:
    t=automorphism(adj,1)
    if t is None:
        continue
    for s in hgens:
        c=mul(inv(t),mul(s,t))
        if c[0] and pg(hgens+[c]).order()==N:
            gg=hgens+[c]
            break
    if gg is not None:
        break
assert gg is not None
# Enumerate the graph group and compute its actual ordinary classes.
G=closure(gg,N)
assert len(G)==N
cc={}
rows=[]
conjs=[(s,inv(s)) for s in gg]
for g in G:
    if g in cc:
        continue
    j=len(rows)
    q=[g]
    cc[g]=j
    for x in q:
        for s,t in conjs:
            y=mul(s,mul(x,t))
            if y not in cc:
                cc[y]=j
                q.append(y)
    rows.append((g,order(g),len(q)))
assert len(cc)==sum(sz for _,_,sz in rows)==N
ambient=defaultdict(list)
for g,d,sz in rows:
    ambient[d].append(sz)
print("J2 ordinary classes",sorted((d,sorted(v)) for d,v in ambient.items()),flush=True)

def evaluate(name,H):
    size=len(H)
    assert N%size==0
    hit={cc[h] for h in H}
    missed=[(g.hex(),d,sz) for i,(g,d,sz) in enumerate(rows) if i not in hit]
    D=sum(sz for _,_,sz in missed)
    keep,K=[],{I}
    for h in sorted(H):
        if h not in K:
            keep.append(h)
            K=closure(keep,size)
            assert K is not None
            if len(K)==size:
                break
    assert K==H
    rest=set(H)
    cgs=[(s,inv(s)) for s in keep]
    counts=Counter()
    while rest:
        q=[rest.pop()]
        counts[order(q[0])]+=1
        for x in q:
            for a,b in cgs:
                y=mul(a,mul(x,b))
                if y in rest:
                    rest.remove(y)
                    q.append(y)
    L=sieve(ambient,counts)
    assert L<=D
    print(name,"degree",N//size,"|H|",size,"L",L,"D",D,
          "delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
    if 325*D<89*N:
        print("STRICT HIT subgroup generator hex",[h.hex() for h in keep],
              "missed (rep hex,order,size)",missed,flush=True)

evaluate("J2 vertex stabilizer",{p for p in G if p[0]==0})
evaluate("J2 edge stabilizer",{p for p in G if {p[0],p[1]}=={0,1}})
used=set()
for x,d,sz in rows:
    if d not in (2,3,5,7) or (d,sz) in used:
        continue
    used.add((d,sz))
    powers=[x]
    for _ in range(2,d):
        powers.append(mul(powers[-1],x))
    normH=set()
    # Restrict possible exponents on one moved letter before comparing permutations.
    i=next(i for i in range(100) if x[i]!=i)
    for h in G:
        j=h[i]
        for z in powers:
            if z[j]==h[x[i]] and mul(h,x)==mul(z,h):
                normH.add(h)
                break
    evaluate(f"J2 cyclic normalizer order={d} class_size={sz}",normH)

for size in (2160,1920,1152,720,600,336,300,60):
    L=sum(sum(v) for d,v in ambient.items() if size%d)
    print("J2 any H of order",size,"divisibility lower",Fraction(L,N),
          "325L-89|G|",325*L-89*N,"EXCLUDED" if 325*L>=89*N else "DIVISIBILITY INCONCLUSIVE")
```
