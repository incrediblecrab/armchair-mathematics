```python
from pathlib import Path
import tempfile

source = r'''
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic

B = 256
DEPTH = 5

def edge(i,j):
    return (i,j) if i<j else (j,i)

def cross(p,q):
    a,b=p; c,d=q
    return a<c<b<d or c<a<d<b

@lru_cache(None)
def triang(i,j):
    if j-i<2:
        return ((),)
    return tuple(tuple(sorted(L+R+((i,k),)*(k-i>1)+((k,j),)*(j-k>1)))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))

def canonical(T,N):
    return min(tuple(sorted(edge((k+s*a)%N,(k+s*b)%N) for a,b in T))
               for k in range(N) for s in (-1,1))

def enc(v):
    return sum(a*B**k for k,a in enumerate(v))

def dec(m,n):
    v=[]
    for _ in range(n):
        a=(m+B//2)%B-B//2
        v.append(a); m=(m-a)//B
    assert m==0
    return tuple(v)

def mul(A,F):
    out={}
    for i,a in A.items():
        for j,b in F.items():
            k=i+j
            out[k]=out.get(k,0)+a*b
    return out

def plus(A,F):
    out=A.copy()
    for k,b in F.items():
        out[k]=out.get(k,0)+b
    return out

def ptolemy(T):
    n=len(T); N=n+3
    units=[B**i for i in range(n)]
    @lru_cache(None)
    def P(p):
        a,b=p
        if b-a in (1,N-1):
            return {0:1}
        if p in T:
            return {units[T.index(p)]:1}
        k=next(i for i,e in enumerate(T) if cross(p,e))
        c,d=T[k]
        f=plus(mul(P(edge(a,c)),P(edge(b,d))),
               mul(P(edge(a,d)),P(edge(b,c))))
        return {m-units[k]:v for m,v in f.items()}
    for a,b,c,d in combinations(range(N),4):
        assert mul(P((a,c)),P((b,d)))==plus(
            mul(P((a,b)),P((c,d))),mul(P((a,d)),P((b,c))))
    return {p:{dec(m,n):v for m,v in P(p).items()}
            for p in combinations(range(N),2) if p[1]-p[0] not in (1,N-1)}

def jobs(n):
    N=n+3
    seeds=sorted({canonical(T,N) for T in triang(0,N-1)})
    out=[]
    for si,T in enumerate(seeds):
        P=ptolemy(T)
        flips=[next(p for p in P if p not in T and
                    [i for i,e in enumerate(T) if cross(p,e)]==[k]) for k in range(n)]
        for k,l in combinations(range(n),2):
            u,v=flips[k],flips[l]
            if cross(u,v):
                continue
            def shift(p):
                a,b=sorted(P[p])
                assert list(P[p].values())==[1,1]
                return tuple(y-x for x,y in zip(a,b))
            V,W=shift(u),shift(v)
            if not any(a*b for a,b in zip(V,W)):
                continue
            det=lambda i,j: V[i]*W[j]-V[j]*W[i]
            if not any(det(i,j) for i,j in combinations(range(n),2)):
                continue
            ij=next((ij for ij in combinations(range(n),2) if abs(det(*ij))==1),None)
            assert ij is not None
            F=tuple(p for p in P if p not in T and p not in (u,v)
                    and not cross(p,u) and not cross(p,v))
            out.append((si,k,l,T,P,u,v,V,W,ij,F))
    return seeds,out

class Hit(Exception):
    pass

def search(job,depth=DEPTH):
    si,k,l,T,P,u,v,V,W,(i,j),F=job
    n=len(T); det=V[i]*W[j]-V[j]*W[i]
    def split(x):
        s=(x[i]*W[j]-x[j]*W[i])//det
        h=(V[i]*x[j]-V[j]*x[i])//det
        r=tuple(a-s*b-h*c for a,b,c in zip(x,V,W))
        assert r[i]==r[j]==0
        return enc(r),s,h
    proj=[split(tuple(int(k==a) for a in range(n)))[0] for k in range(n)]
    data={p:[(*split(x),a) for x,a in P[p].items()] for p in F}
    def width(rows,k):
        vals=[row[k] for row in rows]
        return max(vals)-min(vals)
    ds=max((width(rows,1) for rows in data.values()),default=0)
    dh=max((width(rows,2) for rows in data.values()),default=0)
    # No quotient-coordinate aliasing, including the two flank steps.
    assert 5*max((max(map(abs,dec(r,n))) for rows in data.values()
                  for r,s,h,a in rows),default=0)+2*max(
                      max(map(abs,dec(g,n))) for g in proj)<B//2
    rad=2*depth*ds+1
    mass=max((sum(P[p].values()) for p in F),default=1)
    bits=(mass**(2*depth)).bit_length()+1
    digits=2*depth*(ds+rad*dh)+1
    mask=((1<<(digits*bits))-1)//((1<<bits)-1)<<(bits-1)
    factor={}
    for p,rows in data.items():
        s0=min(row[1] for row in rows); h0=min(row[2] for row in rows)
        A={}
        for r,s,h,a in rows:
            shift=bits*((s-s0)+rad*(h-h0))
            A[r]=A.get(r,0)+(a<<shift)
        factor[p]=A
    # Each packed row represents a genuine bivariate polynomial. Offsets
    # depend only on the factor multiset, never on the flank or center.
    stats=Counter()
    first_mixed=None
    def visit(word,allowed,A):
        nonlocal first_mixed
        stats['Q']+=1
        stats['degree'+str(len(word))]+=1
        for axis,g in enumerate(proj):
            if g==0:
                # The three tilted rows differ only by a geometric factor.
                stats['automatic_equality_classes']+=len(A)
                continue
            for r,left in A.items():
                right=A.get(r+2*g)
                if right is None:
                    continue
                center=A.get(r+g,0)
                lr=left*right; cc=center*center
                diff=cc-lr
                stats['flank_classes']+=1
                if diff==0:
                    stats['identities']+=1
                    continue
                if diff>0 and not (diff&mask):
                    stats['coefficientwise_strict']+=1
                    continue
                # A negative coefficient is not a counterexample. Evaluate
                # the signed polynomial exactly, including opposite tilts.
                stats['mixed_or_negative']+=1
                if first_mixed is None:
                    first_mixed=(word,axis,dec(r+g,n))
                terms=[]
                digitmask=(1<<bits)-1
                idx=0
                while cc or lr:
                    a=(cc&digitmask)-(lr&digitmask)
                    if a:
                        terms.append((idx%rad,idx//rad,a))
                    idx+=1; cc>>=bits; lr>>=bits
                for m,h in product((-8,-3,-1,0,1,3,8),repeat=2):
                    weights=[(m*s+h*t,a) for s,t,a in terms]
                    low=min(w for w,a in weights)
                    val=sum(a<<(w-low) for w,a in weights)
                    if val<0:
                        # The packed polynomial uses X=1/z, Y=1/t.
                        raise Hit(dict(seed=T,flips=(u,v),Q=word,axis=axis,
                                      beta=dec(r+g,n),v=V,w=W,
                                      log2_z=-m,log2_t=-h))
        if len(word)<depth:
            for a,p in enumerate(allowed):
                tail=tuple(q for q in allowed[a:] if not cross(p,q))
                visit(word+(p,),tail,mul(A,factor[p]))
    visit((),F,{0:1})
    return stats,first_mixed

def key(job):
    return job[:3]
'''

with tempfile.NamedTemporaryFile(mode="w",prefix="twoflip_",suffix=".py",
                                 delete=False) as f:
    f.write(source)
    module_path=f.name
exec(compile(source,module_path,"exec"))
print("Reusable module:",module_path,flush=True)

for n in (5,6):
    seeds,J=jobs(n)
    print("A"+str(n),"triangulations",len(triang(0,n+2)),
          "dihedral representatives",len(seeds),"eligible flip pairs",len(J),flush=True)
    # Start with a nonfan pair whose compatible residuals have the largest
    # single-variable Ptolemy expansion, then the most residual diagonals.
    def priority(job):
        _,_,_,T,P,u,v,V,W,ij,F=job
        fan=bool(set(T[0]).intersection(*map(set,T[1:])))
        return (not fan,max((sum(P[p].values()) for p in F),default=0),len(F))
    job=max(J,key=priority)
    start=monotonic()
    try:
        counts,mixed=search(job)
    except Hit as exc:
        print("STRICT TILT HIT:",exc,flush=True)
        break
    print("job",key(job),"seed",job[3],"flips",job[5:7],
          "shifts",job[7:9],"counts",dict(counts),
          "first non-coefficientwise class",mixed,
          "seconds",round(monotonic()-start,2),flush=True)
```
