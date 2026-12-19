```python
from math import gcd, prod
from itertools import combinations
from functools import lru_cache
from sympy import factorint, primerange
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Certify forbidden symmetric quadruples before searching the starting block.
# {0,b,c,b+c} projects to y²=x(x-e1)(x-e2), x=x0+b*c*(b+c)*t.
# P0=(x0,b*c*(b+c)) has double (e2,0).
def reduce2(v,B):
    for k in sorted(B,reverse=True):
        if v>>k & 1: v ^= B[k]
    return v

def add2(v,B):
    v=reduce2(v,B)
    if v: B[v.bit_length()-1]=v

def val(a,p):
    k=0
    while a%p==0:
        k+=1
        a//=p
    return k,a

def local(a,p):
    k,u=val(a,p)
    if p==2:
        return (k&1) | ((u%4==3)<<1) | ((u%8 in (3,5))<<2)
    return (k&1) | ((pow(u%p,(p-1)//2,p)!=1)<<1)

def kval(e,x):
    return tuple(x-a if x!=a else prod(a-b for b in e if b!=a) for a in e)

def sel(e):
    bad=sorted({2}|{int(p) for a,b in combinations(e,2) for p in factorint(b-a)})
    G=[-1]+bad
    cols=[int(i==0 and a==-1) for i in range(2) for a in G]
    off=1
    for p in bad:
        w=3 if p==2 else 2
        B={}
        def sample(z):
            a,b,c=(local(v,p) for v in z)
            if a^b^c==0: add2(a|(b<<w),B)
        for x in e: sample(kval(e,x))
        if p==2:
            for x in (1,3,5,7): sample(tuple(x-4*a for a in e))
        for v in range(max(val(b-a,p)[0] for a,b in combinations(e,2))+5):
            if len(B)==w: break
            for a in e:
                for h in range(1,8 if p==2 else p):
                    if h%p: sample(kval(e,a+h*p**v))
                if len(B)==w: break
        if len(B)!=w: return None
        for i in range(2):
            for j,a in enumerate(G):
                cols[i*len(G)+j] |= reduce2(local(a,p)<<(i*w),B)<<off
        off+=2*w
    C={}
    for v in cols: add2(v,C)
    return len(cols)-len(C)

primes=[int(p) for p in primerange(3,180)]
squares={p:{j*j%p for j in range(p)} for p in primes}
def tors_bound(e):
    g=0
    for p in primes:
        if len({a%p for a in e})<3: continue
        n=1
        for x in range(p):
            z=prod(x-a for a in e)%p
            n+=1 if z==0 else 2*(z in squares[p])
        g=gcd(g,n)
        if g==8: break
    return g

primitive=[]
rank_counts={}
for b in range(1,28):
    for c in range(b+1,57-b):
        if gcd(b,c)!=1: continue
        d=b+c
        e=(0,c*c-b*b,c*c)
        r=sel(e)
        rank_counts[r]=rank_counts.get(r,0)+1
        if r!=2 or tors_bound(e)!=8: continue
        x0=c*d
        y0=b*c*d
        assert y0*y0==prod(x0-a for a in e)
        slope_num=3*x0*x0-2*sum(e)*x0+e[1]*e[2]
        assert slope_num**2==(2*y0)**2*(e[2]+2*x0-sum(e))
        # All eight rational points are E[2] and P0+E[2].
        # Their only abscissa above e2 is x0 (translation by e2 negates P0).
        assert e[1]*e[2]<e[2]*x0
        primitive.append((0,b,c,d))
print("symmetric primitive quadruples by 2-Selmer dimension:",rank_counts)
print("certified forbidden primitive shapes:",len(primitive),
      "of span <=18:",[z for z in primitive if z[-1]<=18])

L=57
block=(0,1,3,7,8)
shapes=primitive+[(0,1,2,3),(0,3,8,14,19,22),(0,2,13,22,33,35)]
forbidden={tuple(b+h*x for x in z) for z in shapes
           for h in range(1,56//z[-1]+1) for b in range(57-h*z[-1])}
exc={(8,26,28,30),(14,38,40,52),(19,33,37,39)}
pool=IDPool(start_from=58)
clauses=[[1]]+CardEnc.equals(list(range(1,58)),13,vpool=pool,
                              encoding=EncType.seqcounter).clauses
clauses += [[-x-1 for x in z] for z in forbidden]
for s in range(1,112):
    pairs={}
    for i in range(max(0,s-56),(s+1)//2):
        j=s-i
        v=pool.id(("pair",i,j))
        pairs[j-i]=v
        clauses.extend(([-v,i+1],[-v,j+1],[-i-1,-j-1,v]))
    if len(pairs)<=3: continue
    flags=[]
    for D in exc:
        if set(D)<=pairs.keys():
            f=pool.id(("exception",s,D))
            flags.append(f)
            clauses.extend([[-f,p if d in D else -p] for d,p in pairs.items()])
    clauses.extend(c+flags for c in CardEnc.atmost(list(pairs.values()),3,vpool=pool,
                                                   encoding=EncType.seqcounter).clauses)
status={True:[],False:[],None:[]}
first=None
with Solver(name="g4",bootstrap_with=clauses) as solver:
    for b in range(49):
        solver.conf_budget(18000)
        ok=solver.solve_limited(assumptions=[1+b+x for x in block])
        status[ok].append(b)
        if ok and first is None:
            M=sorted(x-1 for x in solver.get_model() if 1<=x<=57)
            H=set(M)
            assert len(H)==13 and all(b+x in H for x in block)
            assert not any(set(z)<=H for z in forbidden)
            for s in range(1,112):
                D=tuple(sorted(j-i for i,j in combinations(M,2) if i+j==s))
                assert len(D)<4 or D in exc
            first=b,M
print("forbidden affine subsets:",len(forbidden))
print("offsets SAT / UNSAT / unresolved:",status[True],status[False],status[None])
print("surviving witness, if any:",first)

# On the rank-one quotient locate the correct base point for a multiple sieve.
from fractions import Fraction as F
E=(0,32,35)
P=(F(56),F(168))
def plus(A,B):
    if A is None: return B
    if B is None: return A
    x,y=A; h,k=B
    if x==h and y==-k: return None
    m=(3*x*x-134*x+1120)/(2*y) if A==B else (k-y)/(h-x)
    z=m*m+67-x-h
    return z,m*(x-z)-y
A=None
for n in range(1,6):
    A=plus(A,P)
    if n==3: print("3P+(32,0):",tuple(map(str,plus(A,(F(32),F(0))))))
    if n in (1,5): print("n, x(nP), (x(nP)+112)/168:",
                          n,str(A[0]),str((A[0]+112)/168))
```
