```python
from collections import Counter
from functools import cache, lru_cache
from itertools import product, permutations, combinations_with_replacement
from math import comb
from fractions import Fraction
from time import monotonic
import sympy as sp

start = monotonic()
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def mask(xs):
    return sum(1 << x for x in set(xs))

@cache
def add(U,x):
    return U if U >> x & 1 else U | mask(y^x for y in bits(U))

@lru_cache(60000)
def span(s):
    U=1
    for p in bits(s):
        U=add(U,p)
    return U

def dim(U):
    return U.bit_count().bit_length()-1

level={1}
spaces={1}
for j in range(5):
    level={add(U,p) for U in level for p in range(1,32) if not U>>p&1}
    spaces.update(level)
subs={U:[D for D in spaces if not D&~U] for U in spaces}

def lin(b,p):
    z=0
    for i in bits(p):
        z ^= b[i]
    return z

GL=[tuple(lin(b,p) for p in range(8)) for b in permutations(range(1,8),3)
    if dim(span(mask(b)))==3]
GL2=[(0,a,b,a^b) for a,b in permutations((1,2,3),2)]
def image(s,g):
    return mask(g[p] for p in bits(s))

# Designate a thin coloop e. The other directions lie in a 3-space.
# Every remaining thin direction is in the chosen section. The two
# marked points are arbitrary points of full fibers, not just section lifts.
seen=set(); jobs=[]
for colors in product((0,1,2),repeat=7):
    f=mask(i+1 for i,c in enumerate(colors) if c==2)
    h=mask(i+1 for i,c in enumerate(colors) if c==1)
    if not f or dim(span(f|h))!=3 or (f,h) in seen:
        continue
    orbit=[(image(f,g),image(h,g)) for g in GL]
    seen.update(orbit)
    aut=[g for g,v in zip(GL,orbit) if v==(f,h)]
    shears=[tuple(lin(s,p) for p in range(8)) for s in product(range(4),repeat=3)
            if all(lin(s,p)==0 for p in bits(h))]
    pairs={tuple(sorted(((p,x),(q,y)))) for p in bits(f) for q in bits(f)
           for x in range(4) for y in range(4) if (p,x)!=(q,y)}
    while pairs:
        A,B=min(pairs,key=lambda ab:(max(ab[0][1],ab[1][1]),ab))
        (p,x),(q,y)=A,B
        images={(g[p],g[q]) for g in aut}
        shifts={(s[p],s[q]) for s in shears}
        pairs.difference_update(tuple(sorted(((a,g[x]^u),(b,g[y]^v))))
                                for a,b in images for u,v in shifts for g in GL2)
        d=max(x,y).bit_length()
        for keep in (False,True):
            jobs.append((d,f,h,keep,(p,x),(q,y)))
jobs.sort()
print("planned pair representatives by auxiliary kernel dimension",
      dict(Counter(z[0] for z in jobs)),"seed color orbits",
      len({(f,h) for _,f,h,_,_,_ in jobs}),flush=True)

@cache
def gauss(n,j):
    return 1 if j in (0,n) else gauss(n-1,j-1)+(gauss(n-1,j)<<j)

@cache
def injections(n,s):
    v=1
    for i in range(s): v *= (1<<n)-(1<<i)
    return v

@cache
def geom(k,E):
    # A subspace U has projected space D, kernel dimension j, and
    # graph map D -> K/K_j with kernel T.
    return [(D,T,j,gauss(k,j)*injections(k-j,dim(D)-dim(T)))
            for D in subs[E] for T in subs[D] for j in range(k+1-dim(D)+dim(T))]

@lru_cache(4096)
def subcores(k,f,h,keep):
    out=[]
    for D,T,j,mult in geom(k,span(f|h)):
        F,H=D&f,T&h
        if span(F|H)!=D or (j and not F and not keep): continue
        if not j: F,H=0,F|H
        out.append((dim(D)+j,T,j,F,H,bool(j and keep),mult))
    return out

@lru_cache(40000)
def flags(k,f,h,keep,marks,z):
    # Core, z ordinary coloops, and (if marks is nonempty) one
    # distinguished coloop with one generic point on each marked line.
    r=k+dim(span(f|h))+bool(marks)+z
    a=[1]+[0]*((1<<max(r-1,0))-1)
    types=Counter()
    for ru,T,j,F,H,keepU,mult in subcores(k,f,h,keep):
        patterns=[((),0,1)]
        if marks:
            inside=tuple(p for p in marks if T>>p&1)
            outside=len(marks)-len(inside)
            if outside: patterns.append(((),1,outside))
            # Without e, both optional points can be present exactly when
            # their projected lines mod U are distinct rank-two spaces.
            if outside==2 and not (T>>(marks[0]^marks[1])&1):
                patterns.append(((),2,1))
            # With e, precisely the lines whose other endpoint is in U
            # are already spanned. If there are none, e is an ordinary coloop.
            patterns.append((inside,0 if inside else 1,1))
        for submarks,newcols,choices in patterns:
            for i in range(z+1):
                cols=i+newcols
                rank=ru+bool(submarks)+cols
                if 0<rank<r:
                    types[rank,j,F,H,keepU,submarks,cols]+=mult*choices*comb(z,i)
    for (q,*key),mult in types.items():
        off=1<<(q-1)
        for i,v in enumerate(flags(*key)):
            a[off+i]+=mult*v
    return tuple(a)

def gamma(k,f,h,keep,marks):
    b=list(flags(k,f,h,keep,marks,0 if marks else 1))
    assert len(b)==256
    for j in range(8):
        for i in range(256):
            if i>>j&1: b[i]-=b[i^(1<<j)]
    g=[0]*5
    for s in range(128):
        if not (s&(s<<1)): g[s.bit_count()]+=b[255^s]
    return tuple(g)

t,n=sp.symbols("t n")
V=sp.Matrix([[i**j for j in range(7)] for i in range(7)])
R=(720*V.inv()).tolist()
R=[[int(v) for v in row] for row in R]
def disc27(e,d,c,b,a):
    I=12*a*e-3*b*d+c*c
    J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return 4*I**3-J**2

def coefficients(values):
    return [sum(a*b for a,b in zip(row,values)) for row in R]

@lru_cache(8192)
def sturm(g):
    P=sp.Poly.from_list(list(g[::-1]),t,domain=sp.QQ)
    F=P.sqf_part()
    chain=F.sturm()
    def var(s):
        seq=[v for v in s if v]
        return sum(a!=b for a,b in zip(seq,seq[1:]))
    return (P.degree(),F.degree(),var([sp.sign(b.LC())*(-1)**b.degree() for b in chain]),
            var([sp.sign(b.TC()) for b in chain]),var([sp.sign(b.LC()) for b in chain]))

cuts=(Fraction(-1),Fraction(-1,4),Fraction(-1,32))
outcomes=Counter(); stats=Counter(); done=Counter(); unique=set(); misses=Counter()
prev=None; worst=None; firstmiss=None; mincut=[None]*3
for job in jobs:
    if monotonic()-start>235:
        print("budget stop, first unprocessed job",job,flush=True)
        break
    d,f,h,keep,(p,x),(q,y)=job
    group=(d,f,h,keep)
    if group!=prev:
        flags.cache_clear()
        subcores.cache_clear()
        prev=group
    F=mask(a|(u<<3) for a in bits(f) for u in range(1<<d))
    if keep: F |= mask(u<<3 for u in range(1,1<<d))
    a,b=p|(x<<3),q|(y<<3)
    def g(marks):
        return gamma(5-d,F,h,keep,marks)
    B,X,Y,Z=g(()),g((a,)),g((b,)),g(tuple(sorted((a,b))))
    if f.bit_count()==1 and h.bit_count()==2 and not keep:
        assert B==(9765,1138266,12577437,21637502,3258976)
        assert Z==(34335,3927360,42636269,72014972,10632128)
    U=tuple(v-w for v,w in zip(X,B))
    Vv=tuple(v-w for v,w in zip(Y,B))
    W=tuple(s-v-w+y0 for s,v,w,y0 in zip(Z,X,Y,B))
    basis=(B,U,Vv,W)
    unique.add((B,*sorted((U,Vv)),W))
    assert min(min(g0[0],g0[-1]) for g0 in basis)>0
    def at(m,n):
        return tuple(v+m*u+n*w+m*n*z for v,u,w,z in zip(*basis))
    # 720^2 times the true coefficient tensor of 27 disc_t.
    vals=[coefficients([disc27(*at(i,j)) for j in range(7)]) for i in range(7)]
    tensor=[coefficients(col) for col in zip(*vals)]
    assert tensor[0][0]==720**2*disc27(*B)
    positive=all(v>0 for row in tensor for v in row)
    stats["strict_positive_tensors"]+=int(positive)
    stats["positive_entries"]+=sum(v>0 for row in tensor for v in row)
    stats["nonpositive_entries"]+=sum(v<=0 for row in tensor for v in row)
    for j,c in enumerate(cuts):
        v=min((-1,1,-1)[j]*sum(z*c**i for i,z in enumerate(poly)) for poly in basis)
        if mincut[j] is None or v<mincut[j]: mincut[j]=v
        if v<=0:
            misses[j]+=1
            if firstmiss is None: firstmiss=(job,j,v)
    for M in (0,1,16,1024,10**9):
        valsN=[sum(y*M**i for i,y in enumerate(row)) for row in tensor]
        roots=[] if all(i>0 for i in valsN) else sp.Poly.from_list(valsN[::-1],n).intervals(
            eps=sp.Rational(1,16),inf=0)
        stats["slices"]+=1
        stats["nonnegative_discriminant_roots"]+=len(roots)
        ns={0,1,10**9}
        for (lo,hi),_ in roots:
            ns.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
        for N in ns:
            G=at(M,N)
            key=sturm(G)
            outcomes[key]+=1
            if disc27(*G)==0: stats["integer_discriminant_zeros"]+=1
            if key[2]-key[3]!=key[1]:
                print("FAIL",job,M,N,G,key,"corners",B,X,Y,Z,flush=True)
                raise SystemExit
    done[d]+=1
    weight=(f.bit_count()*32+h.bit_count()+1+31*keep)
    if worst is None or weight>worst[0]: worst=(weight,job,B,X,Y,Z)
    if sum(done.values())%100==0:
        print("progress",dict(done),"seconds",round(monotonic()-start,1),flush=True)
print("completed by d",dict(done),"distinct bilinear families up to parameter swap",len(unique))
print("exact tensor/slice results",dict(stats),"squarefree Sturm",dict(outcomes))
print("signed cut minima",tuple(map(str,mincut)),"cut misses",dict(misses),"first miss",firstmiss)
print("densest completed seed check (size,job,G00,G10,G01,G11)",worst)
```
