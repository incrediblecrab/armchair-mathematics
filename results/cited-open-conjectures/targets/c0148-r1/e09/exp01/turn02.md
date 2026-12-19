```python
from collections import Counter, defaultdict
from itertools import accumulate
from math import factorial, prod
from tempfile import NamedTemporaryFile
import pickle, time

def parts(n,w,h):
    if not n:
        yield ()
    elif h:
        for i in range(min(n,w),0,-1):
            for p in parts(n-i,i,h-1):
                yield (i,)+p

def comp(p,N,L):
    return tuple(i for i in (L-x for x in reversed(p+(0,)*(N-len(p)))) if i)

def contains(p,r):
    return len(p)>=len(r) and all(x>=y for x,y in zip(p,r))

def cells(p):
    return [(x-j-1,1+sum(y>j for y in p[i+1:]))
            for i,x in enumerate(p) for j in range(x)]

def dom(p,r):
    return all(x<=y for x,y in zip(accumulate(p),accumulate(r+(0,)*len(p))))

jobs=defaultdict(list)
for h in range(1,14):
    for r in parts(h,h,h):
        for N in range(len(r),2*len(r)):
            for L in range(r[0],2*r[0]):
                u=comp(r,N,L)
                if sum(u)>=14 and not contains(u,r) and not contains(r,u):
                    jobs[r].append((N,L,u))
print("sources, rectangles:",len(jobs),sum(map(len,jobs.values())))
print("sources by size:",sorted(Counter(map(sum,jobs)).items()))
print("maximum complement size, D, B:",
      tuple(max(f(cells(u)) for js in jobs.values() for N,L,u in js)
            for f in (len,lambda c:sum(a for a,b in c),lambda c:sum(b for a,b in c))))

def source_generic(r,H):
    # First Macdonald difference operator times the alternant, as in turn 1.
    # Enumerate only Weyl permutations with every resulting exponent in [0,r[0]].
    h=sum(r)
    H=min(H,h)
    c=cells(r)
    A=sum(a for a,b in c)
    B=sum(b for a,b in c)
    S=A+1
    bound=(1<<h)*factorial(h)*factorial(H)
    bits=(2*bound+1).bit_length()
    mask=(1<<bits)-1
    base=1<<bits
    powers=[[1<<(bits*(a+b*S)) for b in range(H+1)] for a in range(r[0]+1)]
    cr=prod(1-powers[a][b] for a,b in c)
    r0=r+(0,)*(H-len(r))
    E=sum(powers[a][H-1-i] for i,a in enumerate(r0))
    mon={}
    result={}
    for p0 in parts(h,r[0],H):
        if not dom(p0,r):
            continue
        p=p0+(0,)*(H-len(p0))
        beta=[0]*H
        groups={}
        def visit(i,used,sign,ew):
            if i<0:
                v=tuple(sorted(beta,reverse=True))
                if v in mon:
                    a,b=groups.get(v,(0,0))
                    groups[v]=(a+sign,b+sign*ew)
                return
            x=p[i]+H-1-i
            lo=max(0,x-r[0])
            hi=min(H-1,x)
            free=(((1<<(hi+1))-(1<<lo)) & ~used)
            while free:
                bit=free & -free
                free-=bit
                j=bit.bit_length()-1
                beta[i]=x-j
                visit(i-1,used|bit,-sign if (used>>(j+1)).bit_count()%2 else sign,
                      ew+powers[x-j][j])
        if p==r0:
            val=cr
            off=0
        else:
            visit(H-1,0,1,0)
            ep=sum(powers[a][H-1-i] for i,a in enumerate(p))
            val,rem=divmod(sum((w-z*E)*mon[v] for v,(z,w) in groups.items()),E-ep)
            assert rem==0,(r,p,"eigen-equation")
            off=sum(z*mon[v] for v,(z,w) in groups.items())
        mon[p]=val
        val+=off
        terms=[]
        i=0
        while val:
            z=val&mask
            if z>=base//2:
                z-=base
            if z:
                b,a=divmod(i,S)
                assert abs(z)<=bound and b<=B
                terms.append((a,b,z))
            val=(val-z)>>bits
            i+=1
        # At q=t all P are Schur: all off-diagonal integral coefficients vanish.
        if p!=r0:
            diag=Counter()
            for a,b,z in terms:
                diag[a+b]+=z
            assert not any(diag.values()),(r,p0)
        result[p0]=terms
    return result

t0=time.monotonic()
cache={}
cost=Counter()
total_terms=0
for r,js in jobs.items():
    cache[r]=source_generic(r,max(N for N,L,u in js))
    total_terms+=sum(map(len,cache[r].values()))
    for N,L,u in js:
        cu=cells(u)
        n,D,B=len(cu),sum(a for a,b in cu),sum(b for a,b in cu)
        nt=sum(len(p)<=N for p in cache[r])
        cost["target-rectangle pairs"]+=nt
        cost["target-m triples"]+=nt*D
        cost["scalar slots"]+=nt*((1+D-n)*D+B*D*(D+1)//2)
    if sum(r)>=12 and len(cache)%12==0:
        print("sources done",len(cache),"elapsed",round(time.monotonic()-t0,1),flush=True)
print("generic source-target pairs, nonzero bivariate terms:",
      sum(map(len,cache.values())),total_terms)
print("sweep dimensions:",dict(cost))
with NamedTemporaryFile(prefix="wilson_complements_",suffix=".pickle",dir=".",delete=False) as f:
    pickle.dump((dict(jobs),cache),f,protocol=5)
    print("generic cache file:",f.name)
```
