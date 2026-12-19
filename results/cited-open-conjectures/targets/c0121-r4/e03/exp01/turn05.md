```python
from itertools import combinations, product
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

T=((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11),(9,12))
n=len(T)
def edge(a,b): return min(a,b),max(a,b)
ix={e:i for i,e in enumerate(T)}
E=set(T)|{edge(i,(i+1)%13) for i in range(13)}
B=sp.zeros(n)
for a,b,c in combinations(range(13),3):
    es=((a,b),(b,c),(a,c))
    if set(es)<=E:
        for s,t in zip(es,es[1:]+es[:1]):
            if s in ix and t in ix:
                B[ix[s],ix[t]]+=1
                B[ix[t],ix[s]]-=1
assert B.det()==1
def rows(M): return tuple(tuple(map(int,M.row(i))) for i in range(n))
BB,BI=rows(B),rows(B.inv())
def mv(M,x): return tuple(sum(a*b for a,b in zip(row,x)) for row in M)
def unit(j): return tuple(int(i==j) for i in range(n))
def cross(a,b,u,v): return a<u<b<v or u<a<v<b
@cache
def lp(a,b,rev=False):
    if (a,b) in E: return {unit(ix.get((a,b),-1)):1}
    t=next(t for t in (reversed(T) if rev else T) if cross(a,b,*t))
    P=Counter()
    for c,d in (t,t[::-1]):
        for x,m in lp(*edge(a,c),rev).items():
            for y,l in lp(*edge(b,d),rev).items():
                P[tuple(i+j-(k==ix[t]) for k,(i,j) in enumerate(zip(x,y)))]+=m*l
    return dict(P)

@cache
def fence(e):
    P=lp(*e)
    assert P==lp(*e,True) and set(P.values())=={1}
    z=[mv(BI,x) for x in P]
    o=tuple(map(min,zip(*z)))
    bits=set()
    for x in z:
        a=tuple(i-j for i,j in zip(x,o))
        assert set(a)<={0,1}
        bits.add(sum(b<<i for i,b in enumerate(a)))
    I=tuple(i for i in range(n) if any(b>>i&1 for b in bits))
    nei={i:[j for j in I if BB[i][j]] for i in I}
    path=[min(i for i in I if len(nei[i])<=1)]
    while len(path)<len(I):
        path.append(next(j for j in nei[path[-1]] if j not in path))
    assert sum(map(len,nei.values()))==2*(len(I)-1)
    rel=[]
    for i,j in zip(path,path[1:]):
        s={(b>>i&1,b>>j&1) for b in bits}
        assert len(s)==3 and ((0,1) in s)!=((1,0) in s)
        rel.append((i,j,(1,0) not in s))
    rebuilt=set()
    for v in product((0,1),repeat=len(path)):
        if all((v[k]<=v[k+1] if le else v[k]>=v[k+1]) for k,(_,_,le) in enumerate(rel)):
            rebuilt.add(sum(b<<i for i,b in zip(path,v)))
    assert rebuilt==bits
    return o,bits,path[0],tuple(rel),I

@cache
def states(caps,t):
    if not caps: return ((),) if t==0 else ()
    return tuple((v,)+s for v in range(max(0,t-sum(caps[1:])),min(caps[0],t)+1)
                 for s in states(caps[1:],t-v))
@cache
def transitions(m,le):
    return np.array([[comb(m-a,b-a) if le and b>=a else
                      comb(a,b) if not le and b<=a else 0
                      for b in range(m+1)] for a in range(m+1)],dtype=object)
@cache
def startweights(m):
    return np.array([comb(m,a) for a in range(m+1)],dtype=object)

def coefficient(F,mu,H):
    # At seed edge i the state gives the number of 1s of each arc type.
    # For m labeled strings, after a column with a ones is fixed, a <=
    # successor of count b has C(m-a,b-a) choices; a >= successor C(a,b).
    S=[states(tuple(m if i in f[4] else 0 for m,f in zip(mu,F)),H[i]) for i in range(n)]
    if not all(S): return 0
    arr=[np.asarray(s,dtype=np.intp) for s in S]
    unary=[np.ones(len(s),dtype=object) for s in S]
    pair={}
    for fidx,(f,m) in enumerate(zip(F,mu)):
        r=f[2]
        unary[r]*=startweights(m)[arr[r][:,fidx]]
        for i,j,le in f[3]:
            D=transitions(m,le)[arr[i][:,fidx,None],arr[j][None,:,fidx]]
            if j<i: i,j,D=j,i,D.T
            if (i,j) in pair: pair[i,j]=pair[i,j]*D
            else: pair[i,j]=D
    def pop(i,j):
        return pair.pop((i,j)) if i<j else pair.pop((j,i)).T
    live=set(range(n)); ans=1
    while live:
        cand=[]
        for i in live:
            ns=tuple(j for j in live if edge(i,j) in pair)
            if len(ns)<=2:
                cost=len(S[i])
                for j in ns: cost*=len(S[j])
                cand.append((cost,i,ns))
        _,i,ns=min(cand)
        if not ns:
            ans*=sum(unary[i])
        elif len(ns)==1:
            j=ns[0]; unary[j]*=unary[i]@pop(i,j)
        else:
            j,k=sorted(ns)
            Z=(pop(i,j).T*unary[i])@pop(i,k)
            if (j,k) in pair: pair[j,k]=pair[j,k]*Z
            else: pair[j,k]=Z
        live.remove(i)
    return int(ans)

cases=[
    (((1,4),(4,7),(7,10),(1,10),(1,7),(4,7)),4,
     (67,192,12,57,32,150),(0,22,0,0,21,0),(8,216,36)),
    (((1,4),(4,7),(7,10),(1,10),(4,10),(7,10)),6,
     (67,150,640,25,320,780),(0,0,12,0,538,0),(24,624,15))
]
for arcs,J,mm,cc,expected in cases:
    j=J-1; v=mv(BI,unit(j))
    es=tuple(dict.fromkeys(arcs)); F=[fence(e) for e in es]
    bit_sums=[tuple(((m>>i)&1)+2*((c>>i)&1) for i in range(n)) for m,c in zip(mm,cc)]
    # For any odd replication of each labeled factor, all three pair
    # multiplicities on each triangle remain odd. A 2e_j signing persists
    # by assigning each additional pair of replicas opposite signs.
    diffs={(0,)*n}
    projected=[Counter(),Counter()]
    for e,m,c in zip(arcs,mm,cc):
        bits=fence(e)[1]
        D={tuple((a>>i&1)-(b>>i&1) for i in range(n))
           for a,b in product(bits,repeat=2) if a^b==m and a&b==c}
        assert D
        diffs={tuple(x+y for x,y in zip(p,d)) for p in diffs for d in D}
        active={i for i in range(n) if m>>i&1}
        while active:
            todo=[active.pop()]; run=0
            while todo:
                u=todo.pop(); run|=1<<u
                ns={i for i in active if BB[u][i]}
                todo.extend(ns); active-=ns
            for z,t in enumerate(((0,1,4),(2,3,4))):
                p=run & sum(1<<i for i in t)
                if p: projected[z][p]+=1
    assert tuple(2*x for x in v) in diffs and (0,)*n not in diffs
    assert all(len(q)==3 and all(p.bit_count()==2 and k%2 for p,k in q.items()) for q in projected)
    def center(w):
        mu=tuple(sum(a for a,d in zip(w,arcs) if d==e) for e in es)
        h2=tuple(sum(a*b[i] for a,b in zip(w,bit_sums)) for i in range(n))
        assert not any(c%2 for c in h2)
        return mu,tuple(c//2 for c in h2)
    @cache
    def triple(mu,h):
        return tuple(coefficient(F,mu,tuple(a+d*b for a,b in zip(h,v))) for d in (-1,0,1))
    def check(w):
        mu,h=center(w); A,b,C=triple(mu,h)
        assert A and C
        o=tuple(sum(m*f[0][i] for m,f in zip(mu,F)) for i in range(n))
        alpha=mv(BB,tuple(a+b for a,b in zip(o,h)))
        if b*b<=A*C:
            print("NONPOSITIVE",T,arcs,w,mu,J,alpha,(A,b,C),flush=True)
        return Fraction(b*b,A*C),w,alpha,(A,b,C)
    assert check((1,)*6)[3]==expected
    best=None; num=0
    for w in product((1,3,5),repeat=6):
        result=check(w); num+=1
        if best is None or result<best: best=result
    print("ODD GRID",J,"labeled choices",num,"distinct (M,midpoint)",triple.cache_info().currsize,
          "minimum",best,flush=True)
    tails=[]
    for i in range(6):
        w=tuple(101 if i==k else 1 for k in range(6))
        tails.append(check(w))
    print("ONE MASK x101",J,"minimum",min(tails),flush=True)
    for k in (3,5,7,9,11,13,15):
        ratio,_,alpha,abc=check((k,)*6)
        print("ALL MASKS x",k,"j",J,"ratio",ratio,
              "alpha",alpha,"triple",abc,flush=True)
    triple.cache_clear(); states.cache_clear()
```
